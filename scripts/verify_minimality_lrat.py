#!/usr/bin/env python3
"""
Deterministic SAT + ASCII LRAT minimality verifier for Maximum-Loss Core Existence.

Combined with the Lean 4.36.0 universal theorems in `MaxLossCore/UniversalTheory.lean`:
  - `core_exists_k_eq_one` (k = 1)
  - `core_exists_n_le_two_k` (n <= 2k, i.e., ceil(n/k) <= 2)
  - `exact_strict_order_and_mindiam_reduction` (exact reduction from arbitrary symmetric
    non-negative dissimilarities with ties to strict edge orders satisfying SB1-SB5)

Verifies UNSAT via CaDiCaL (`--lrat=true --binary=false`) and independent `lrat-check`
for all six nontrivial pairs (n, k) with 1 <= n <= 8:
  (5, 2), (6, 2), (7, 2), (7, 3), (8, 3), (8, 2)
and `(9, 4)` (included by default; pass `--n-le-8-only` to run only the 6 n<=8 cases).

All acceptance-critical checks use explicit conditional exceptions (never `assert`),
so verification remains fully enforced under `python3 -O` / PYTHONOPTIMIZE.
"""

import argparse
import hashlib
import itertools
import json
import math
import os
import pathlib
import shutil
import subprocess
import tempfile
import time


def require(cond: bool, msg: str):
    if not cond:
        raise RuntimeError(msg)


def canon_parts(n, k):
    def gen(i, blocks):
        if i == n:
            yield tuple(tuple(b) for b in blocks)
            return
        for idx in range(len(blocks)):
            blocks[idx].append(i)
            yield from gen(i + 1, blocks)
            blocks[idx].pop()
        if len(blocks) < k:
            blocks.append([i])
            yield from gen(i + 1, blocks)
            blocks.pop()
    return list(gen(0, []))


def build_airtight_cnf(n, k):
    """Build exact DIMACS CNF encoding existence of a strict edge-order on K_n
    satisfying (SB1)-(SB5) with empty strict-all 1-core for k-clusterings."""
    tau = (n + k - 1) // k
    require(tau >= 3, f"Use universal greedy-matching theorem for tau={tau} <= 2")
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(edges)
    e_idx = {}
    for idx, (i, j) in enumerate(edges):
        e_idx[(i, j)] = idx
        e_idx[(j, i)] = idx

    v_cnt = 0

    def nv():
        nonlocal v_cnt
        v_cnt += 1
        return v_cnt

    lt = {}
    for a in range(m):
        for b in range(a + 1, m):
            v = nv()
            lt[(a, b)] = v
            lt[(b, a)] = -v

    clauses = []
    for a in range(m):
        for b in range(a + 1, m):
            for c in range(b + 1, m):
                clauses.append([-lt[(a, b)], -lt[(b, c)], lt[(a, c)]])
                clauses.append([lt[(a, b)], lt[(b, c)], -lt[(a, c)]])

    e01 = e_idx[(0, 1)]
    S_star = tuple(range(tau))
    # (SB1)
    for i in S_star:
        for j in S_star:
            if i < j and (i, j) != (0, 1):
                clauses.append([lt[(e_idx[(i, j)], e01)]])
    # (SB2)
    coals = list(itertools.combinations(range(n), tau))
    for S in coals:
        if 0 in S and 1 in S:
            continue
        s_edges = [e_idx[(S[a], S[b])] for a in range(tau) for b in range(a + 1, tau)]
        clauses.append([lt[(e01, e)] for e in s_edges])
    # (SB3)
    for j in range(2, tau - 1):
        clauses.append([lt[(e_idx[(0, j)], e_idx[(0, j + 1)])]])
    # (SB4)
    for j in range(tau, n - 1):
        clauses.append([lt[(e_idx[(0, j)], e_idx[(0, j + 1)])]])
    # (SB5)
    for j in range(2, tau):
        clauses.append([lt[(e_idx[(0, 2)], e_idx[(1, j)])]])

    parts = canon_parts(n, k)

    cache_all_lt = {}

    def get_all_lt(E1_key, e2):
        key = (E1_key, e2)
        if key in cache_all_lt:
            return cache_all_lt[key]
        if len(E1_key) == 1:
            v = lt[(E1_key[0], e2)]
            cache_all_lt[key] = v
            return v
        v = nv()
        for e1 in E1_key:
            clauses.append([-v, lt[(e1, e2)]])
        cache_all_lt[key] = v
        return v

    cache_ltmax = {}

    def get_ltmax(E1, E2):
        E1_key = tuple(sorted(E1))
        E2_key = tuple(sorted(e for e in E2 if e not in E1_key))
        key = (E1_key, E2_key)
        if key in cache_ltmax:
            return cache_ltmax[key]
        if not E2_key:
            cache_ltmax[key] = None
            return None
        if not E1_key:
            cache_ltmax[key] = True
            return True
        disj = [get_all_lt(E1_key, e2) for e2 in E2_key]
        if len(disj) == 1:
            cache_ltmax[key] = disj[0]
            return disj[0]
        out = nv()
        clauses.append([-out] + disj)
        cache_ltmax[key] = out
        return out

    for part in parts:
        blk_of = {v: blk for blk in part for v in blk}
        dev_vars = []
        for S in coals:
            conds = []
            possible = True
            for i in S:
                E1 = [e_idx[(i, j)] for j in S if j != i]
                E2 = [e_idx[(i, j)] for j in blk_of[i] if j != i]
                lv = get_ltmax(E1, E2)
                if lv is None:
                    possible = False
                    break
                if lv is not True:
                    conds.append(lv)
            if not possible:
                continue
            if not conds:
                dev_vars = [True]
                break
            dv = nv()
            for c in conds:
                clauses.append([-dv, c])
            dev_vars.append(dv)
        if dev_vars == [True]:
            continue
        require(bool(dev_vars), f"Unexpected empty clause for (n={n}, k={k})")
        clauses.append(dev_vars)

    return v_cnt, clauses, len(parts), len(coals)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-le-8-only", action="store_true", help="Verify only the 6 n<=8 cases (skip (9,4))")
    ap.add_argument("--include-9-4", action="store_true", help="Include (9,4) (enabled by default)")
    ap.add_argument("--receipt", type=str, default=None, help="Optional JSON receipt output path")
    args = ap.parse_args()

    cadical = shutil.which("cadical")
    lrat_check = shutil.which("lrat-check")
    require(bool(cadical), "Prerequisite `cadical` not found on PATH")
    require(bool(lrat_check), "Prerequisite `lrat-check` not found on PATH")

    cases = [(5, 2), (6, 2), (7, 2), (7, 3), (8, 3), (8, 2)]
    if not args.n_le_8_only:
        cases.append((9, 4))

    receipts = []
    with tempfile.TemporaryDirectory(prefix="mlc_lrat_") as tmp:
        for n, k in cases:
            t0 = time.time()
            nvars, clauses, nparts, ncoals = build_airtight_cnf(n, k)
            t_build = time.time() - t0
            cnf_path = os.path.join(tmp, f"n{n}_k{k}.cnf")
            lrat_path = os.path.join(tmp, f"n{n}_k{k}.lrat")
            with open(cnf_path, "w", encoding="utf-8") as f:
                f.write(f"p cnf {nvars} {len(clauses)}\n")
                for cl in clauses:
                    f.write(" ".join(map(str, cl)) + " 0\n")
            cnf_sha = sha256_file(cnf_path)

            t1 = time.time()
            proc = subprocess.run(
                [cadical, "-q", "--lrat=true", "--binary=false", cnf_path, lrat_path],
                capture_output=True, text=True, check=False
            )
            t_solve = time.time() - t1
            require(proc.returncode == 20, f"Expected UNSAT (rc=20) for ({n},{k}), got rc={proc.returncode}")

            t2 = time.time()
            chk = subprocess.run([lrat_check, cnf_path, lrat_path], capture_output=True, text=True, check=False)
            t_check = time.time() - t2
            require(
                chk.returncode == 0 and "c VERIFIED" in chk.stdout,
                f"lrat-check failed for ({n},{k}): rc={chk.returncode}\n{chk.stdout}\n{chk.stderr}"
            )
            lrat_bytes = os.path.getsize(lrat_path)
            os.unlink(lrat_path)
            os.unlink(cnf_path)

            rec = {
                "n": n, "k": k, "tau": (n + k - 1) // k,
                "partitions": nparts, "coalitions": ncoals,
                "vars": nvars, "clauses": len(clauses),
                "cnf_sha256": cnf_sha,
                "status": "UNSAT",
                "lrat_verified": True,
                "lrat_bytes": lrat_bytes,
                "build_s": round(t_build, 3),
                "solve_s": round(t_solve, 3),
                "check_s": round(t_check, 3),
            }
            receipts.append(rec)
            print(
                f"PASS (n={n}, k={k}, tau={rec['tau']}): parts={nparts} vars={nvars} cl={len(clauses)} "
                f"solve={t_solve:.2f}s lrat-check=VERIFIED ({t_check:.2f}s, {lrat_bytes/1e6:.2f} MB)",
                flush=True,
            )

    if args.receipt:
        pathlib.Path(args.receipt).write_text(json.dumps(receipts, indent=2) + "\n", encoding="utf-8")
    print(f"=== MINIMALITY LRAT VERIFICATION: ALL {len(receipts)}/{len(receipts)} CASES VERIFIED UNSAT ===")


if __name__ == "__main__":
    main()
