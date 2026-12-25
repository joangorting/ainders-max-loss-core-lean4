#!/usr/bin/env python3
"""
Zero-dependency (Python stdlib only) exact rational/integer independent auditor for:
  "Maximum-Loss Core Emptiness in the Euclidean Plane: Exact Agent Minimality,
   Explicit Planar alpha-Core Lower Bound, and Machine-Checked Lean 4 Verification"

Acceptance-critical checks use explicit conditional exceptions (AuditFailure), never
Python `assert`, so verification remains fully active under `python3 -O` / PYTHONOPTIMIZE.

Independently verifies from scratch (zero floating-point arithmetic in any decision):
  1. Full JSON schema & metadata consistency (strict `type(x) is int`, rejecting JSON Booleans
     as integers; exact rational verification of `alpha_float`), plus exact cross-checks of:
       - 9 Z^2 coordinates and (alphaSqNum, alphaSqDen) against lean/MaxLossCore/WitnessR2.lean
       - full 346-leaf CertTree AST (type-strict) against lean/MaxLossCore/CertificateTree.lean
       - both positive-control clusterings against lean/MaxLossCore/PositiveControls.lean
  2. Strict 2D Euclidean metric axioms (pairwise distinctness, symmetry, zero diagonal,
     exact integer-squared triangle inequality) on all 9 points in Z^2.
  3. Exhaustive check across ALL 3^9 = 19,683 labeled 3-clusterings (including empty
     clusters) AND all 18,150 surjective 3-clusterings against ALL 466 eligible coalitions
     of sizes 3..9 (9,172,278 assignment-coalition pairs):
       - strict-all 1-core: 0; (8/7)-core: 0; (1147/1000)-core: 0
       - open interval alpha^2 < 324850/246773: strict-all = 0, weak-plus-one-strict = 0
       - exact endpoint alpha^2 = 324850/246773: strict-all = 90 labeled (15 unordered:
         11 weak-blocked by {0,4,8} and 4 weak-blocked by {1,4,8}), weak-plus-one-strict = 0
  4. Independent verification of:
       - the 346-leaf decision-tree certificate (reachability & depth 8),
       - the 7-level LP attainment exponent matrix E parsed directly from paper/*.tex
         (all 252 unordered triangle inequalities + all 2,076 leaf comparisons + 5-step chain),
       - the 4-point 1D weak-blocking distinction on {0,1,2,4}, k=2 (8 strict-all vs. 0 weak),
       - both Lean-formalized positive controls with strict partition coverage/disjointness.
  5. Strict distribution hygiene: exact MANIFEST.sha256 file-set & SHA-256 coverage,
     zero empty directories, zero symlinks, zero .lake/.olean/build artifacts, full
     directory/filename/content/PDF-stream scan for internal & external identifiers,
     and forbidden Lean token audit.
"""

import hashlib
import itertools
import json
import math
import os
import pathlib
import re
import sys
import zlib
from decimal import Decimal
from fractions import Fraction


class AuditFailure(ValueError):
    """Raised on any failed audit or integrity check (immune to python -O)."""


def require(cond: bool, msg: str):
    if not cond:
        raise AuditFailure(msg)


def is_strict_int(x) -> bool:
    """True iff x is an exact Python int (strictly rejecting bool subclasses)."""
    return type(x) is int


def _reject_json_constant(s: str):
    raise AuditFailure(f"Non-finite JSON constant rejected: {s!r}")


def load_json_exact(text: str):
    """Parse JSON with exact decimal tokens (Decimal), never binary IEEE-754 floats."""
    return json.loads(text, parse_float=Decimal, parse_constant=_reject_json_constant)


def strict_equal(a, b) -> bool:
    """Type-strict recursive equality (rejects False == 0 / True == 1 coercions)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, tuple):
        return len(a) == len(b) and all(strict_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(strict_equal(a[k], b[k]) for k in a)
    return a == b


def sq_dist(p, q):
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    return dx * dx + dy * dy


def check_exact_euclidean_triangle(sq_ab, sq_bc, sq_ac):
    """Exact integer check for sqrt(sq_ab) + sqrt(sq_bc) >= sqrt(sq_ac)."""
    diff = sq_ac - sq_ab - sq_bc
    if diff <= 0:
        return True
    return diff * diff <= 4 * sq_ab * sq_bc


def parse_lean_witness(witness_path: pathlib.Path):
    txt = witness_path.read_text(encoding="utf-8")
    pts = {}
    for m in re.finditer(r"\|\s*⟨(\d+),\s*_⟩\s*=>\s*\((-?\d+),\s*(-?\d+)\)", txt):
        pts[int(m.group(1))] = [int(m.group(2)), int(m.group(3))]
    m_num = re.search(r"def\s+alphaSqNum\s*:\s*ℕ\s*:=\s*(\d+)", txt)
    m_den = re.search(r"def\s+alphaSqDen\s*:\s*ℕ\s*:=\s*(\d+)", txt)
    require(len(pts) == 9 and set(pts.keys()) == set(range(9)),
            f"Expected 9 indexed points in WitnessR2.lean, got {sorted(pts.keys())}")
    require(bool(m_num and m_den), "Could not parse alphaSqNum / alphaSqDen from WitnessR2.lean")
    return [pts[i] for i in range(9)], int(m_num.group(1)), int(m_den.group(1))


def parse_lean_cert_tree(cert_path: pathlib.Path):
    """Parse `def r2CertTree : CertTree := ...` from CertificateTree.lean into JSON-equivalent AST."""
    txt = cert_path.read_text(encoding="utf-8")
    m = re.search(r"def\s+r2CertTree\s*:\s*CertTree\s*:=\s*(.*?)\n\n/--", txt, flags=re.S)
    require(bool(m), "Could not locate r2CertTree definition in CertificateTree.lean")
    body = m.group(1)
    tokens = re.findall(r"\(|\)|\.leaf|\.branch2|\.branch3|\d+", body)
    pos = [0]

    def parse_node():
        require(pos[0] < len(tokens), "Unexpected EOF while parsing r2CertTree")
        tok = tokens[pos[0]]
        if tok == "(":
            pos[0] += 1
            node = parse_node()
            require(pos[0] < len(tokens) and tokens[pos[0]] == ")", "Expected closing ')' in r2CertTree")
            pos[0] += 1
            return node
        if tok == ".leaf":
            pos[0] += 1
            vals = []
            for _ in range(6):
                require(pos[0] < len(tokens) and tokens[pos[0]].isdigit(), "Expected nat in .leaf")
                vals.append(int(tokens[pos[0]]))
                pos[0] += 1
            return ["LEAF", vals]
        if tok == ".branch2":
            pos[0] += 1
            require(pos[0] < len(tokens) and tokens[pos[0]].isdigit(), "Expected nat agent in .branch2")
            v = int(tokens[pos[0]])
            pos[0] += 1
            c0 = parse_node()
            c1 = parse_node()
            return ["NODE", v, [c0, c1]]
        if tok == ".branch3":
            pos[0] += 1
            require(pos[0] < len(tokens) and tokens[pos[0]].isdigit(), "Expected nat agent in .branch3")
            v = int(tokens[pos[0]])
            pos[0] += 1
            c0 = parse_node()
            c1 = parse_node()
            c2 = parse_node()
            return ["NODE", v, [c0, c1, c2]]
        raise AuditFailure(f"Unexpected token {tok!r} while parsing r2CertTree")

    tree = parse_node()
    require(pos[0] == len(tokens), f"Trailing unparsed tokens in r2CertTree: {tokens[pos[0]:pos[0]+5]}")
    return tree


def parse_lean_positive_controls(pc_path: pathlib.Path):
    """Parse c1D (Fin 9 -> Fin 3) and cR2_8 (Fin 8 -> Fin 3) from PositiveControls.lean."""
    txt = pc_path.read_text(encoding="utf-8")

    def extract_map(name, n):
        m = re.search(rf"def\s+{name}\s*:\s*Fin\s+{n}\s*→\s*Fin\s+3(.*?)(?=\n(?:def|theorem|lemma|/--))",
                      txt, flags=re.S)
        require(bool(m), f"Could not parse `def {name}` in PositiveControls.lean")
        mp = {}
        for mm in re.finditer(r"\|\s*⟨(\d+),\s*_⟩\s*=>\s*(\d+)", m.group(1)):
            mp[int(mm.group(1))] = int(mm.group(2))
        require(set(mp.keys()) == set(range(n)), f"Incomplete Fin {n} match in `def {name}`")
        by_lbl = {}
        for i in range(n):
            by_lbl.setdefault(mp[i], []).append(i)
        return sorted(sorted(b) for b in by_lbl.values())

    return extract_map("c1D", 9), extract_map("cR2_8", 8)


def parse_paper_lp_matrix(tex_path: pathlib.Path):
    """Parse the 9x9 LP exponent matrix E directly from paper/max_loss_core_disproof.tex."""
    txt = tex_path.read_text(encoding="utf-8")
    m = re.search(r"E\s*=\s*\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", txt, flags=re.S)
    require(bool(m), f"Could not locate exponent matrix E in {tex_path}")
    body = m.group(1).strip()
    rows_raw = [r.strip() for r in body.split(r"\\") if r.strip()]
    require(len(rows_raw) == 9, f"Expected 9 rows in LP matrix E, got {len(rows_raw)}")
    E = []
    for r_idx, row_str in enumerate(rows_raw):
        cells = [c.strip() for c in row_str.split("&")]
        require(len(cells) == 9, f"Expected 9 columns in LP matrix row {r_idx}, got {len(cells)}")
        row = []
        for c_idx, cell in enumerate(cells):
            if cell == "-":
                row.append(None)
            else:
                require(re.fullmatch(r"\d+", cell) is not None,
                        f"Invalid LP matrix cell ({r_idx},{c_idx}): {cell!r}")
                row.append(int(cell))
        E.append(row)
    return E


def audit_lp_witness(E, tree):
    """Exact algebraic verification (zero floats) of the 7-level LP metric d(i,j)=2^(E[i][j]/5):
    - 9x9 symmetric with None on diagonal and strict ints in 0..6 off-diagonal,
    - all 504 ordered (252 unordered) nontrivial triangle inequalities,
    - all 2,076 leaf comparisons E[i][y] + 1 <= E[i][w] across all 346 leaves,
    - all 6 edges of the 5-step upper-bound chain max(d14,d48)->d47->d27->d25->d58->d18."""
    require(isinstance(E, list) and len(E) == 9 and all(isinstance(r, list) and len(r) == 9 for r in E),
            "LP exponent matrix E must be 9x9")
    for i in range(9):
        require(E[i][i] is None, f"LP matrix diagonal E[{i}][{i}] must be None")
        for j in range(9):
            if i == j:
                continue
            require(is_strict_int(E[i][j]) and 0 <= E[i][j] <= 6,
                    f"LP matrix entry E[{i}][{j}]={E[i][j]!r} not a strict int in 0..6")
            require(E[i][j] == E[j][i], f"LP matrix asymmetry at ({i},{j})")

    # Exact integer proof that 1 + 2^(2/5) > 2^(6/5) and 1 + 2^(1/5) < 2^(6/5):
    #   (131/100)^5 < 4  =>  2^(2/5) > 131/100  =>  1 + 2^(2/5) > 231/100
    #   (23/10)^5 > 64   =>  2^(6/5) < 230/100
    #   (115/100)^5 > 2  =>  2^(1/5) < 115/100  =>  1 + 2^(1/5) < 215/100
    #   (229/100)^5 < 64 =>  2^(6/5) > 229/100
    require(131 ** 5 < 4 * (100 ** 5) and 23 ** 5 > 64 * (10 ** 5), "Algebraic bound sanity failed")
    require(115 ** 5 > 2 * (100 ** 5) and 229 ** 5 < 64 * (100 ** 5), "Algebraic bound sanity failed")

    # Thus for sorted a <= b <= c in {0..6}: 2^(a/5) + 2^(b/5) >= 2^(c/5) iff NOT (c - a == 6 and b - a <= 1).
    tri_checked = 0
    for i in range(9):
        for j in range(9):
            if i == j:
                continue
            for k in range(9):
                if k == i or k == j:
                    continue
                a, b = sorted((E[i][j], E[j][k]))
                c = E[i][k]
                require(not (c - a == 6 and b - a <= 1),
                        f"LP matrix triangle inequality failed at ({i},{j},{k}): exponents ({E[i][j]},{E[j][k]},{E[i][k]})")
                tri_checked += 1
    require(tri_checked == 504, f"Expected 504 ordered triangles, got {tri_checked}")

    chain_edges = {
        ((1, 4), (4, 7)),
        ((4, 8), (4, 7)),
        ((4, 7), (2, 7)),
        ((2, 7), (2, 5)),
        ((2, 5), (5, 8)),
        ((5, 8), (1, 8)),
    }
    chain_seen = set()
    distinct_comps = set()
    total_comps = 0
    leaves = 0

    def walk(node):
        nonlocal total_comps, leaves
        if node[0] == "LEAF":
            leaves += 1
            i0, i1, i2, m0, m1, m2 = node[1]
            S = (i0, i1, i2)
            W = (m0, m1, m2)
            for idx, i in enumerate(S):
                w = W[idx]
                for y in S:
                    if y == i:
                        continue
                    total_comps += 1
                    lhs = (min(i, y), max(i, y))
                    rhs = (min(i, w), max(i, w))
                    distinct_comps.add((lhs, rhs))
                    if (lhs, rhs) in chain_edges:
                        chain_seen.add((lhs, rhs))
                    require(E[i][y] + 1 <= E[i][w],
                            f"LP matrix violates leaf {leaves} comparison d({i},{y})*alpha <= d({i},{w}): "
                            f"E[{i}][{y}]={E[i][y]}, E[{i}][{w}]={E[i][w]}")
            return
        for ch in node[2]:
            walk(ch)

    walk(tree)
    require(leaves == 346 and total_comps == 2076 and len(distinct_comps) == 166,
            f"Unexpected LP tree counts: leaves={leaves}, comps={total_comps}, distinct={len(distinct_comps)}")
    require(chain_seen == chain_edges, f"Missing 5-step chain edges in certificate: {sorted(chain_edges - chain_seen)}")
    return tri_checked // 2, total_comps, len(distinct_comps)


def validate_json_schema(data):
    require(isinstance(data, dict), "Top-level JSON must be an object")
    req_keys = {
        "n", "k", "tau", "points_Z2", "alpha_sq_num", "alpha_sq_den",
        "alpha_float", "tree_leaves", "tree_max_depth", "tree",
        "pos_ctrl_1d_x_proj", "pos_ctrl_first8_R2",
    }
    require(req_keys.issubset(set(data.keys())), f"Missing JSON keys: {sorted(req_keys - set(data.keys()))}")
    for key, val in (("n", 9), ("k", 3), ("tau", 3), ("tree_leaves", 346), ("tree_max_depth", 8)):
        require(is_strict_int(data[key]) and data[key] == val,
                f"Invalid JSON integer field {key}={data[key]!r} (expected {val})")
    require(isinstance(data["points_Z2"], list) and len(data["points_Z2"]) == 9, "points_Z2 must have 9 entries")
    for p in data["points_Z2"]:
        require(isinstance(p, list) and len(p) == 2 and all(is_strict_int(x) for x in p),
                f"Invalid integer lattice point: {p!r}")
    P_num, Q_den = data["alpha_sq_num"], data["alpha_sq_den"]
    require(is_strict_int(P_num) and is_strict_int(Q_den) and P_num > 0 and Q_den > 0, "Invalid alpha_sq_num/den")
    require(math.gcd(P_num, Q_den) == 1, "alpha_sq_num/den must be reduced")
    # Exact decimal-to-rational verification of alpha_float metadata (zero binary float parsing!):
    af = data["alpha_float"]
    require(type(af) is Decimal and af.is_finite(),
            f"alpha_float must be parsed via load_json_exact as finite Decimal, got {type(af).__name__}: {af!r}")
    af_rat = Fraction(af)
    eps = Fraction(1, 10 ** 9)
    target_sq = Fraction(P_num, Q_den)
    require(af_rat > eps and (af_rat - eps) ** 2 <= target_sq <= (af_rat + eps) ** 2,
            f"alpha_float {af} inconsistent with exact sqrt({P_num}/{Q_den}) within 1e-9")


def verify_tree_independent(tree, pts, P_num, Q_den, env=None, only_zero=True, depth=0):
    """Independent Python checker mirroring Lean's checkTree; returns (ok, leaf_count, max_depth)."""
    if env is None:
        env = [(0, 0)]

    def lookup(u):
        for k, v in env:
            if k == u:
                return v
        return None

    if not isinstance(tree, list) or not tree:
        return False, 0, depth
    tag = tree[0]
    if tag == "LEAF":
        if len(tree) != 2 or not isinstance(tree[1], list) or len(tree[1]) != 6:
            return False, 0, depth
        i0, i1, i2, m0, m1, m2 = tree[1]
        if any(not (is_strict_int(x) and 0 <= x < 9) for x in (i0, i1, i2, m0, m1, m2)):
            return False, 0, depth
        if len({i0, i1, i2}) != 3:
            return False, 0, depth
        if i0 == m0 or i1 == m1 or i2 == m2:
            return False, 0, depth
        for u, v in [(i0, m0), (i1, m1), (i2, m2)]:
            lu, lv = lookup(u), lookup(v)
            if lu is None or lv is None or lu != lv:
                return False, 0, depth
        checks = [
            (i0, i1, m0), (i0, i2, m0),
            (i1, i0, m1), (i1, i2, m1),
            (i2, i0, m2), (i2, i1, m2),
        ]
        for a, b, m in checks:
            if P_num * sq_dist(pts[a], pts[b]) > Q_den * sq_dist(pts[a], pts[m]):
                return False, 0, depth
        return True, 1, depth
    elif tag == "NODE":
        if len(tree) != 3:
            return False, 0, depth
        v, children = tree[1], tree[2]
        if not (is_strict_int(v) and 0 <= v < 9) or not isinstance(children, list):
            return False, 0, depth
        if len(children) == 2:
            if not only_zero:
                return False, 0, depth
            ok0, l0, d0 = verify_tree_independent(children[0], pts, P_num, Q_den, [(v, 0)] + env, True, depth + 1)
            ok1, l1, d1 = verify_tree_independent(children[1], pts, P_num, Q_den, [(v, 1)] + env, False, depth + 1)
            return (ok0 and ok1), l0 + l1, max(d0, d1)
        elif len(children) == 3:
            tot = 0
            maxd = depth
            for lbl in range(3):
                ok_i, li, di = verify_tree_independent(children[lbl], pts, P_num, Q_den, [(v, lbl)] + env, False, depth + 1)
                if not ok_i:
                    return False, 0, depth
                tot += li
                if di > maxd:
                    maxd = di
            return True, tot, maxd
        else:
            return False, 0, depth
    return False, 0, depth


def audit_instance(pts, P_num, Q_den):
    """Exact exhaustive audit over ALL 3^9 = 19,683 labeled 3-clusterings AND ALL 466 eligible
    coalitions of sizes 3..9 (9,172,278 assignment-coalition pairs)."""
    n = len(pts)
    require(n == 9, f"Expected 9 points, got {n}")
    sq = [[sq_dist(pts[i], pts[j]) for j in range(n)] for i in range(n)]

    # 1. Exact strict 2D Euclidean metric axioms
    for i in range(n):
        require(sq[i][i] == 0, f"Nonzero diagonal at {i}")
        for j in range(n):
            require(sq[i][j] == sq[j][i], f"Asymmetry at ({i},{j})")
            if i != j:
                require(sq[i][j] > 0, f"Duplicate points {i} and {j}")
            for l in range(n):
                require(check_exact_euclidean_triangle(sq[i][j], sq[j][l], sq[i][l]),
                        f"Triangle inequality violated at ({i},{j},{l})")

    # Precompute ALL 466 eligible coalitions (sizes 3..9) with exact squared losses!
    all_coals = []
    for r in range(3, n + 1):
        for S in itertools.combinations(range(n), r):
            sl = tuple(max(sq[i][j] for j in S) for i in S)
            all_coals.append((S, sl))
    require(len(all_coals) == 466, f"Expected 466 coalitions of size 3..9, got {len(all_coals)}")

    canon_mult = {}
    total_maps = 0
    nonempty_maps = 0
    for c in itertools.product(range(3), repeat=n):
        total_maps += 1
        blocks = {}
        for i, lbl in enumerate(c):
            blocks.setdefault(lbl, []).append(i)
        if len(blocks) == 3:
            nonempty_maps += 1
        key = tuple(sorted(tuple(b) for b in blocks.values()))
        canon_mult[key] = canon_mult.get(key, 0) + 1

    require(total_maps == 19683 and nonempty_maps == 18150,
            f"Unexpected map counts: total={total_maps}, nonempty={nonempty_maps}")
    require(len(canon_mult) == 3281, f"Expected 3281 canonical partitions, got {len(canon_mult)}")

    core_1_count = 0
    core_8_7_count = 0
    core_1147_count = 0
    core_open_strict_count = 0
    core_open_weak_count = 0
    core_closed_strict_count = 0
    core_closed_strict_unordered = 0
    core_closed_weak_count = 0
    endpoint_triad_counts = {}
    worst_ratio_sq = None
    pairs_checked = 0

    for part, mult in canon_mult.items():
        loss_sq = [0] * n
        for blk in part:
            for i in blk:
                loss_sq[i] = max((sq[i][j] for j in blk), default=0)

        best_p_ratio = Fraction(0, 1)
        has_1_dev = False
        has_8_7_dev = False
        has_1147_dev = False
        has_open_strict = False
        has_open_weak = False
        has_closed_strict = False
        has_closed_weak = False
        closed_weak_blockers = []

        for S, sl in all_coals:
            pairs_checked += mult
            ok_1 = True
            ok_8_7 = True
            ok_1147 = True
            ok_open_s = True
            ok_closed_s = True
            ok_closed_w_all = True
            ok_closed_w_one = False
            r_min = None

            for idx, i in enumerate(S):
                li = loss_sq[i]
                si = sl[idx]
                if not (si < li):
                    ok_1 = False
                if not (64 * si < 49 * li):
                    ok_8_7 = False
                if not (1147 * 1147 * si < 1000 * 1000 * li):
                    ok_1147 = False
                if not (li > 0 and P_num * si <= Q_den * li):
                    ok_open_s = False
                if P_num * si < Q_den * li:
                    ok_closed_w_one = True
                else:
                    ok_closed_s = False
                    if P_num * si > Q_den * li:
                        ok_closed_w_all = False
                ri = Fraction(li, si)
                if r_min is None or ri < r_min:
                    r_min = ri

            if r_min > best_p_ratio:
                best_p_ratio = r_min
            if ok_1:
                has_1_dev = True
            if ok_8_7:
                has_8_7_dev = True
            if ok_1147:
                has_1147_dev = True
            if ok_open_s:
                has_open_strict = True
                has_open_weak = True
            if ok_closed_s:
                has_closed_strict = True
            if ok_closed_w_all and ok_closed_w_one:
                has_closed_weak = True
                closed_weak_blockers.append(S)

        if not has_1_dev:
            core_1_count += mult
        if not has_8_7_dev:
            core_8_7_count += mult
        if not has_1147_dev:
            core_1147_count += mult
        if not has_open_strict:
            core_open_strict_count += mult
        if not has_open_weak:
            core_open_weak_count += mult
        if not has_closed_strict:
            core_closed_strict_count += mult
            core_closed_strict_unordered += 1
            key_b = tuple(sorted(closed_weak_blockers))
            endpoint_triad_counts[key_b] = endpoint_triad_counts.get(key_b, 0) + 1
        if not has_closed_weak:
            core_closed_weak_count += mult
        if worst_ratio_sq is None or best_p_ratio < worst_ratio_sq:
            worst_ratio_sq = best_p_ratio

    require(pairs_checked == 19683 * 466, f"Expected 9,172,278 pairs checked, got {pairs_checked}")

    return {
        "total_maps": total_maps,
        "nonempty_maps": nonempty_maps,
        "pairs_checked": pairs_checked,
        "core_1_count": core_1_count,
        "core_8_7_count": core_8_7_count,
        "core_1147_count": core_1147_count,
        "core_open_strict_count": core_open_strict_count,
        "core_open_weak_count": core_open_weak_count,
        "core_closed_strict_count": core_closed_strict_count,
        "core_closed_strict_unordered": core_closed_strict_unordered,
        "core_closed_weak_count": core_closed_weak_count,
        "endpoint_triad_counts": endpoint_triad_counts,
        "worst_ratio_sq": worst_ratio_sq,
    }


def audit_line4_weak_distinction():
    """Verify exact 1D strict-all vs. weak-plus-one-strict distinction on {0,1,2,4}, k=2."""
    xs = [0, 1, 2, 4]
    coals = [S for r in range(2, 5) for S in itertools.combinations(range(4), r)]
    strict_cnt = 0
    weak_cnt = 0
    for c in itertools.product(range(2), repeat=4):
        loss = [max(abs(xs[i] - xs[j]) for j in range(4) if c[j] == c[i]) for i in range(4)]
        s_blocked = False
        w_blocked = False
        for S in coals:
            sl = [max(abs(xs[i] - xs[j]) for j in S) for i in S]
            if all(sl[idx] < loss[i] for idx, i in enumerate(S)):
                s_blocked = True
            if all(sl[idx] <= loss[i] for idx, i in enumerate(S)) and any(sl[idx] < loss[i] for idx, i in enumerate(S)):
                w_blocked = True
        if not s_blocked:
            strict_cnt += 1
        if not w_blocked:
            weak_cnt += 1
    require(strict_cnt == 8 and weak_cnt == 0,
            f"Expected {0,1,2,4} k=2 to have 8 strict-all and 0 weak-plus-one-strict core maps, got ({strict_cnt}, {weak_cnt})")
    return strict_cnt, weak_cnt


def validate_partition(blocks, n, k, label):
    require(isinstance(blocks, list) and 1 <= len(blocks) <= k,
            f"{label}: expected 1..{k} blocks, got {blocks}")
    seen = []
    for blk in blocks:
        require(isinstance(blk, list) and len(blk) >= 1, f"{label}: invalid/empty block {blk}")
        for x in blk:
            require(is_strict_int(x) and 0 <= x < n, f"{label}: invalid agent index {x!r}")
            seen.append(x)
    require(len(seen) == n and sorted(seen) == list(range(n)),
            f"{label}: partition does not disjointly cover 0..{n-1} (got {seen})")


def audit_positive_controls(pts, c1d_blocks, c8_blocks):
    validate_partition(c1d_blocks, 9, 3, "1D positive control")
    validate_partition(c8_blocks, 8, 3, "8-pt R^2 positive control")

    xs = [p[0] for p in pts]
    loss1 = [0] * 9
    for blk in c1d_blocks:
        for i in blk:
            loss1[i] = max((abs(xs[i] - xs[j]) for j in blk), default=0)
    coals_1d = 0
    for r in range(3, 10):
        for S in itertools.combinations(range(9), r):
            coals_1d += 1
            if all(max(abs(xs[i] - xs[j]) for j in S) < loss1[i] for i in S):
                raise AuditFailure(f"1D positive control failed: coalition {S} deviates!")

    pts8 = pts[:8]
    sq8 = [[sq_dist(pts8[i], pts8[j]) for j in range(8)] for i in range(8)]
    loss8 = [0] * 8
    for blk in c8_blocks:
        for i in blk:
            loss8[i] = max((sq8[i][j] for j in blk), default=0)
    coals_8 = 0
    for r in range(3, 9):
        for S in itertools.combinations(range(8), r):
            coals_8 += 1
            if all(max(sq8[i][j] for j in S) < loss8[i] for i in S):
                raise AuditFailure(f"8-point R^2 positive control failed: coalition {S} deviates!")
    return coals_1d, coals_8


def _scan_pdf_bytes_for_pattern(raw: bytes, pat: re.Pattern, path: pathlib.Path):
    no_streams = re.sub(rb"stream\r?\n.*?\r?\nendstream", b"stream\nendstream", raw, flags=re.S)
    if pat.search(no_streams.decode("latin-1", errors="ignore")):
        raise AuditFailure(f"Forbidden identifier in PDF metadata/objects: {path}")
    font_dict_pat = re.compile(rb"/Subtype\s*/(?:Type1C|CIDFontType0C|OpenType)\b|/Length1\b")
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", raw, flags=re.S):
        # Skip only binary embedded font program streams (Type1C/CIDFontType0C/OpenType/TrueType);
        # scan all page content streams, ToUnicode CMaps, XMP metadata, and text streams.
        dict_start = raw.rfind(b"<<", max(0, m.start() - 512), m.start())
        stream_dict = raw[dict_start:m.start()] if dict_start != -1 else b""
        if font_dict_pat.search(stream_dict):
            continue
        chunk = m.group(1)
        try:
            decomp = zlib.decompress(chunk).decode("latin-1", errors="ignore")
        except zlib.error:
            decomp = chunk.decode("latin-1", errors="ignore")
        if pat.search(decomp):
            raise AuditFailure(f"Forbidden identifier in decompressed PDF stream: {path}")


def audit_hygiene(root: pathlib.Path, check_manifest: bool = True):
    # Dynamically assemble identifier patterns so this script itself stays leak-free
    id_pat = re.compile(r"(?<![A-Za-z])" + "d" + "k" + r"\d+", re.IGNORECASE)
    ext_pat = re.compile("iea" + "15mw|" + "fowt" + "_sos", re.IGNORECASE)
    forbidden_exts = {".olean", ".ilean", ".trace", ".pyc", ".aux", ".log"}

    lean_files = []
    discovered_files = set()
    # Walk EVERY entry in root (never follow symlinks)
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dp = pathlib.Path(dirpath)
        if dp != root:
            rel_dp = str(dp.relative_to(root))
            require(not id_pat.search(rel_dp), f"Forbidden internal identifier in directory path: {rel_dp}")
            require(not ext_pat.search(rel_dp), f"Forbidden external identifier in directory path: {rel_dp}")
            require(bool(dirnames or filenames), f"Forbidden empty directory in frozen release: {rel_dp}")
        for d in list(dirnames):
            full_d = dp / d
            rel_d = str(full_d.relative_to(root))
            require(not full_d.is_symlink(), f"Forbidden symlink directory in release: {rel_d}")
            require(d != ".lake", f"Forbidden .lake build/cache directory in frozen release: {rel_d}")
            require(d != "__pycache__", f"Forbidden __pycache__ directory in frozen release: {rel_d}")
            require(not id_pat.search(rel_d), f"Forbidden internal identifier in directory name: {rel_d}")
            require(not ext_pat.search(rel_d), f"Forbidden external identifier in directory name: {rel_d}")
        for fn in sorted(filenames):
            f = dp / fn
            rel = str(f.relative_to(root))
            require(not f.is_symlink(), f"Forbidden symlink file in release: {rel}")
            require(f.suffix not in forbidden_exts, f"Forbidden build/cache artifact in frozen release: {rel}")
            require(not id_pat.search(rel), f"Forbidden internal identifier in filename: {rel}")
            require(not ext_pat.search(rel), f"Forbidden external identifier in filename: {rel}")
            if rel != "MANIFEST.sha256":
                discovered_files.add(rel)
            if f.suffix == ".pdf":
                raw = f.read_bytes()
                _scan_pdf_bytes_for_pattern(raw, id_pat, f)
                _scan_pdf_bytes_for_pattern(raw, ext_pat, f)
                continue
            txt = f.read_text(encoding="utf-8")
            if id_pat.search(txt):
                raise AuditFailure(f"Internal identifier leaked in {rel}")
            if ext_pat.search(txt):
                raise AuditFailure(f"External project identifier leaked in {rel}")
            if f.suffix == ".lean":
                lean_files.append(f)

    forbidden_lean = ("sorry", "axiom", "native_decide", "Float", "implemented_by", "extern", "unsafe", "skipKernelTC")
    for f in sorted(lean_files):
        txt = f.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        stripped = re.sub(r"--.*", "", stripped)
        for bad in forbidden_lean:
            if f.name == "CheckAxioms.lean" and bad == "axiom":
                continue
            if re.search(rf"\b{bad}\b", stripped):
                raise AuditFailure(f"Forbidden Lean token `{bad}` in {f.relative_to(root)}")

    lm = json.loads((root / "lean/lake-manifest.json").read_text(encoding="utf-8"))
    lt_txt = (root / "lean/lakefile.toml").read_text(encoding="utf-8")
    m_name = re.search(r'^name\s*=\s*"([^"]+)"', lt_txt, re.M)
    require(bool(m_name) and lm.get("name") == m_name.group(1),
            f"lake-manifest.json name {lm.get('name')!r} != lakefile.toml name {m_name.group(1) if m_name else None!r}")

    if check_manifest:
        mpath = root / "MANIFEST.sha256"
        require(mpath.is_file(), "Missing MANIFEST.sha256 in release root")
        manifest_entries = {}
        for ln in mpath.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            mm = re.fullmatch(r"([0-9a-f]{64})  (.+)", ln)
            require(bool(mm), f"Malformed MANIFEST.sha256 line: {ln!r}")
            digest, relp = mm.group(1), mm.group(2)
            require(relp not in manifest_entries, f"Duplicate MANIFEST.sha256 entry: {relp}")
            manifest_entries[relp] = digest
        extra = discovered_files - set(manifest_entries.keys())
        missing = set(manifest_entries.keys()) - discovered_files
        require(not extra, f"Unlisted file(s) not covered by MANIFEST.sha256: {sorted(extra)}")
        require(not missing, f"MANIFEST.sha256 file(s) missing from release: {sorted(missing)}")
        for relp, expected_hex in sorted(manifest_entries.items()):
            actual_hex = hashlib.sha256((root / relp).read_bytes()).hexdigest()
            require(actual_hex == expected_hex, f"SHA-256 mismatch for {relp}: {actual_hex} != {expected_hex}")

    return len(lean_files), len(discovered_files)


def main(root_override=None):
    root = pathlib.Path(root_override).resolve() if root_override else pathlib.Path(__file__).resolve().parent.parent
    data = load_json_exact((root / "data/counterexample_r2_n9_k3.json").read_text(encoding="utf-8"))
    validate_json_schema(data)

    pts_json = data["points_Z2"]
    P_num = data["alpha_sq_num"]
    Q_den = data["alpha_sq_den"]

    pts_lean, P_lean, Q_lean = parse_lean_witness(root / "lean/MaxLossCore/WitnessR2.lean")
    require(strict_equal(pts_json, pts_lean), "JSON vs Lean points mismatch!")
    require(strict_equal((P_num, Q_den), (P_lean, Q_lean)), "JSON vs Lean alpha threshold mismatch!")

    tree_lean = parse_lean_cert_tree(root / "lean/MaxLossCore/CertificateTree.lean")
    require(strict_equal(tree_lean, data["tree"]), "JSON vs Lean CertificateTree.lean AST mismatch!")

    c1d_lean, c8_lean = parse_lean_positive_controls(root / "lean/MaxLossCore/PositiveControls.lean")
    c1d_json_canon = sorted(sorted(b) for b in data["pos_ctrl_1d_x_proj"])
    c8_json_canon = sorted(sorted(b) for b in data["pos_ctrl_first8_R2"])
    require(strict_equal(c1d_lean, c1d_json_canon), f"JSON vs Lean c1D mismatch: {c1d_json_canon} vs {c1d_lean}")
    require(strict_equal(c8_lean, c8_json_canon), f"JSON vs Lean cR2_8 mismatch: {c8_json_canon} vs {c8_lean}")
    print(f"[1/6] Full JSON <-> Lean cross-check PASS: strict-int schema, 9 Z^2 pts, alpha^2={P_num}/{Q_den}, 346-leaf AST, both positive controls")

    ok_tree, n_leaves, max_d = verify_tree_independent(data["tree"], pts_json, P_num, Q_den)
    require(ok_tree and n_leaves == 346 and max_d == 8,
            f"Tree check failed: ok={ok_tree}, leaves={n_leaves}, max_depth={max_d}")
    print(f"[2/6] Independent decision-tree check PASS: {n_leaves} leaves, max_depth={max_d}, exact Z^2 arithmetic")

    E_paper = parse_paper_lp_matrix(root / "paper/max_loss_core_disproof.tex")
    tri_n, lp_comps, lp_dist = audit_lp_witness(E_paper, data["tree"])
    print(f"[3/6] Paper LP exponent matrix E PASS (exact algebraic): {tri_n}/252 triangles, {lp_comps}/2076 leaf comparisons ({lp_dist} distinct), 5-step chain OK")

    res = audit_instance(pts_json, P_num, Q_den)
    require(res["core_1_count"] == 0, f"Expected 0 1-core maps, got {res['core_1_count']}")
    require(res["core_8_7_count"] == 0, f"Expected 0 (8/7)-core maps, got {res['core_8_7_count']}")
    require(res["core_1147_count"] == 0, f"Expected 0 (1147/1000)-core maps, got {res['core_1147_count']}")
    require(res["core_open_strict_count"] == 0, f"Expected 0 open strict-core maps, got {res['core_open_strict_count']}")
    require(res["core_open_weak_count"] == 0, f"Expected 0 open weak-core maps, got {res['core_open_weak_count']}")
    require(res["core_closed_strict_count"] == 90 and res["core_closed_strict_unordered"] == 15,
            f"Expected exactly 90 labeled (15 unordered) tight endpoint maps, got {res['core_closed_strict_count']} ({res['core_closed_strict_unordered']})")
    require(res["core_closed_weak_count"] == 0,
            f"Expected 0 weak-plus-one-strict core maps at exact alpha*, got {res['core_closed_weak_count']}")
    expected_triads = {((0, 4, 8),): 11, ((1, 4, 8),): 4}
    require(res["endpoint_triad_counts"] == expected_triads,
            f"Unexpected endpoint triad decomposition: {res['endpoint_triad_counts']} != {expected_triads}")
    require(res["worst_ratio_sq"] == Fraction(P_num, Q_den),
            f"Exact alpha^2 mismatch: {res['worst_ratio_sq']} vs {P_num}/{Q_den}")
    print(f"[4/6] Exhaustive 3^9 = {res['total_maps']} labeled maps x 466 coalitions ({res['pairs_checked']:,} pairs) PASS:")
    print(f"      strict metric=OK, surjective={res['nonempty_maps']}, 1-core=0, (8/7)-core=0, (1147/1000)-core=0,")
    print(f"      open(alpha^2<{P_num}/{Q_den}) strict=0 weak=0; endpoint: strict=90 (15 unordered: 11x{{0,4,8}} + 4x{{1,4,8}}), weak=0")

    c1d_n, c8_n = audit_positive_controls(pts_json, data["pos_ctrl_1d_x_proj"], data["pos_ctrl_first8_R2"])
    l4_s, l4_w = audit_line4_weak_distinction()
    print(f"[5/6] Positive controls & 1D weak-blocking check PASS: 1D proj ({c1d_n} coals), first-8 R^2 ({c8_n} coals), {{0,1,2,4}} k=2 ({l4_s} strict vs {l4_w} weak)")

    n_lean, n_files = audit_hygiene(root, check_manifest=True)
    print(f"[6/6] Exact manifest ({n_files}/{n_files}) & distribution hygiene PASS across {n_lean} Lean files (0 unlisted, 0 empty dirs, 0 symlinks, 0 leaks)")
    print("=== INDEPENDENT ZERO-DEPENDENCY AUDIT: ALL 6/6 CHECKS PASSED ===")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
