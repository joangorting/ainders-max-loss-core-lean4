#!/usr/bin/env python3
"""
87-Test Heterogeneous Control Suite (85 Negative-Control Tamper Rejections + 2 Positive Sanity Controls).

All acceptance-critical checks use explicit conditional exceptions (never `assert`),
so the suite remains fully active under `python3 -O` / PYTHONOPTIMIZE.
Every exception-based test uses `expect_raises` (never catching harness errors inside `try`).

Exercises 7 independent verification layers (85 negative-control rejections + 2 positive controls = 87):
  Layer 1 (18 neg):          Coordinate & distinctness tampers on the 9 Z^2 points
  Layer 2 (12 neg):          Alpha-bound inflation tampers above sqrt(324850/246773)
  Layer 3 (15 neg):          Decision-tree certificate structural & arithmetic tampers
  Layer 4 (10 neg):          Positive-control & exact Euclidean triangle tampers
  Layer 5 ( 9 neg + 1 pos):  SAT CNF & LRAT tampers rejected by lrat-check + L5.08 SAT control
  Layer 6 ( 7 neg):          Live Lean v4.36.0 kernel negative controls (rc == 1 + diagnostic!)
  Layer 7 (14 neg + 1 pos):  Full-artifact & audit-harness regression controls (JSON schema,
                             JSON Boolean-for-int injection, broken LP exponent matrix,
                             unlisted .olean / external-ID filename / empty internal-ID dir /
                             unlisted extra file, Lean-vs-JSON mismatch, symlink, python3 -O,
                             plus L7.14 valid 8-point core positive control)
"""

import argparse
import copy
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import independent_audit as ia
import verify_minimality_lrat as vml


class TamperEscaped(RuntimeError):
    """Raised when a tampered artifact is NOT rejected."""


def require_test(cond: bool, label: str):
    if not cond:
        raise TamperEscaped(f"TAMPER ESCAPED DETECTION: {label}")


def mutate_first_leaf(node, mutator):
    t = copy.deepcopy(node)

    def rec(x):
        if x[0] == "LEAF":
            x[1] = list(mutator(tuple(x[1])))
            return True
        for ch in x[2]:
            if rec(ch):
                return True
        return False

    if not rec(t):
        raise RuntimeError("Could not find leaf in tree")
    return t


def run_all(lean_work_dir=None):
    data = ia.load_json_exact((ROOT / "data/counterexample_r2_n9_k3.json").read_text(encoding="utf-8"))
    pts = data["points_Z2"]
    P_num = data["alpha_sq_num"]
    Q_den = data["alpha_sq_den"]
    tree = data["tree"]

    neg_passed = 0
    pos_passed = 0

    def expect_reject(label, cond_rejected):
        nonlocal neg_passed
        require_test(bool(cond_rejected), label)
        neg_passed += 1

    def expect_raises(label, fn, exc_types=(ia.AuditFailure,)):
        nonlocal neg_passed
        raised = False
        try:
            fn()
        except exc_types:
            raised = True
        require_test(raised, label)
        neg_passed += 1

    def expect_positive(label, cond_accepted):
        nonlocal pos_passed
        require_test(bool(cond_accepted), f"POSITIVE CONTROL FAILED: {label}")
        pos_passed += 1

    # ------------------------------------------------------------------
    # Layer 1 (18 tests): Coordinate & distinctness tampers
    # ------------------------------------------------------------------
    pts_dup = copy.deepcopy(pts)
    pts_dup[6] = list(pts_dup[5])
    expect_raises("L1.01 duplicate p5=p6", lambda: ia.audit_instance(pts_dup, P_num, Q_den))

    pts_dup2 = copy.deepcopy(pts)
    pts_dup2[1] = list(pts_dup2[0])
    expect_raises("L1.02 duplicate p0=p1", lambda: ia.audit_instance(pts_dup2, P_num, Q_den))

    for idx in range(9):
        p_tx = copy.deepcopy(pts)
        p_tx[idx][0] += 500
        ok_x, _, _ = ia.verify_tree_independent(tree, p_tx, P_num, Q_den)
        expect_reject(f"L1.x{idx} shift p{idx}.x +500 rejected by tree", not ok_x)
        if idx < 7:
            p_ty = copy.deepcopy(pts)
            p_ty[idx][1] -= 500
            ok_y, _, _ = ia.verify_tree_independent(tree, p_ty, P_num, Q_den)
            expect_reject(f"L1.y{idx} shift p{idx}.y -500 rejected by tree", not ok_y)

    # ------------------------------------------------------------------
    # Layer 2 (12 tests): Alpha-bound inflation tampers
    # ------------------------------------------------------------------
    inflated_bounds = [
        ("L2.01 P_num + 1", P_num + 1, Q_den),
        ("L2.02 P_num + 10", P_num + 10, Q_den),
        ("L2.03 Q_den - 1", P_num, Q_den - 1),
        ("L2.04 Q_den - 10", P_num, Q_den - 10),
        ("L2.05 alpha = 1148/1000", 1148 * 1148, 1000 * 1000),
        ("L2.06 alpha = 115/100", 115 * 115, 100 * 100),
        ("L2.07 alpha = 6/5", 36, 25),
        ("L2.08 alpha = 5/4", 25, 16),
        ("L2.09 alpha = 4/3", 16, 9),
        ("L2.10 alpha = sqrt(2)", 2, 1),
        ("L2.11 alpha = 3/2", 9, 4),
        ("L2.12 alpha = 2", 4, 1),
    ]
    for label, pn, qd in inflated_bounds:
        ok_t, _, _ = ia.verify_tree_independent(tree, pts, pn, qd)
        expect_reject(f"{label} rejected by tree", not ok_t)

    # ------------------------------------------------------------------
    # Layer 3 (15 tests): Decision-tree certificate tampers
    # ------------------------------------------------------------------
    expect_reject("L3.01 leaf i0=i1", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[0], w[2], w[3], w[4], w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.02 leaf i0=i2", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[0], w[3], w[4], w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.03 leaf i1=i2", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[1], w[3], w[4], w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.04 leaf m0=i0", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[2], w[0], w[4], w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.05 leaf m1=i1", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[2], w[3], w[1], w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.06 leaf m2=i2", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[2], w[3], w[4], w[2])), pts, P_num, Q_den)[0])
    expect_reject("L3.07 leaf corrupt m0", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[2], (w[3] + 1) % 9, w[4], w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.08 leaf corrupt m1", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[2], w[3], (w[4] + 1) % 9, w[5])), pts, P_num, Q_den)[0])
    expect_reject("L3.09 leaf corrupt m2", not ia.verify_tree_independent(
        mutate_first_leaf(tree, lambda w: (w[0], w[1], w[2], w[3], w[4], (w[5] + 1) % 9)), pts, P_num, Q_den)[0])
    expect_reject("L3.10 root onlyZero=False", not ia.verify_tree_independent(
        tree, pts, P_num, Q_den, env=[(0, 0)], only_zero=False)[0])
    expect_reject("L3.11 empty root env []", not ia.verify_tree_independent(
        tree, pts, P_num, Q_den, env=[], only_zero=True)[0])
    t_trunc = copy.deepcopy(tree)
    t_trunc[2] = t_trunc[2][:1]
    expect_reject("L3.12 truncated node children", not ia.verify_tree_independent(
        t_trunc, pts, P_num, Q_den)[0])
    t_swap = copy.deepcopy(tree)
    t_swap[2] = [t_swap[2][1], t_swap[2][0]]
    expect_reject("L3.13 swapped root children", not ia.verify_tree_independent(
        t_swap, pts, P_num, Q_den)[0])
    t_var = copy.deepcopy(tree)
    t_var[1] = (t_var[1] + 1) % 9
    expect_reject("L3.14 corrupted root split var", not ia.verify_tree_independent(
        t_var, pts, P_num, Q_den)[0])
    expect_reject("L3.15 unknown node tag", not ia.verify_tree_independent(
        ["BOGUS", 0, []], pts, P_num, Q_den)[0])

    # ------------------------------------------------------------------
    # Layer 4 (10 tests): Positive-control & metric triangle tampers
    # ------------------------------------------------------------------
    bad_1d_list = [
        [[0, 1, 2, 3, 4, 5, 6, 7, 8]],
        [[0, 1, 5], [2, 3, 4], [6, 7, 8]],
        [[0, 3, 6], [1, 4, 7], [2, 5, 8]],
        [[0, 2, 5, 8], [1, 3, 6], [4, 7]],
    ]
    for idx, b1d in enumerate(bad_1d_list, 1):
        expect_raises(f"L4.0{idx} bad 1D clustering rejected",
                      lambda b=b1d: ia.audit_positive_controls(pts, b, data["pos_ctrl_first8_R2"]))

    # Note: [[0,3,5],[1,4,7],[2,6]] is genuinely blocked by {0,2,5}!
    bad_8_list = [
        [[0, 1, 2, 3, 4, 5, 6, 7]],
        [[0, 3, 5], [1, 4, 7], [2, 6]],
        [[0, 2, 5], [1, 3, 6], [4, 7]],
        [[0, 5, 6], [1, 2, 3], [4, 7]],
    ]
    for idx, b8 in enumerate(bad_8_list, 5):
        expect_raises(f"L4.0{idx} bad 8-pt clustering rejected",
                      lambda b=b8: ia.audit_positive_controls(pts, data["pos_ctrl_1d_x_proj"], b))

    expect_reject("L4.09 triangle violation 1+1 < 3", not ia.check_exact_euclidean_triangle(1, 1, 9))
    expect_reject("L4.10 triangle violation 2+2 < 5", not ia.check_exact_euclidean_triangle(4, 4, 25))

    # ------------------------------------------------------------------
    # Layer 5 (10 tests): SAT CNF & LRAT proof tampers
    # ------------------------------------------------------------------
    cadical = shutil.which("cadical")
    lrat_check = shutil.which("lrat-check")
    require_test(bool(cadical), "Prerequisite `cadical` not found on PATH")
    require_test(bool(lrat_check), "Prerequisite `lrat-check` not found on PATH")

    with tempfile.TemporaryDirectory(prefix="mlc_tamper_lrat_") as tmp:
        nvars, clauses, _, _ = vml.build_airtight_cnf(6, 2)
        cnf_p = os.path.join(tmp, "n6_k2.cnf")
        lrat_p = os.path.join(tmp, "n6_k2.lrat")
        with open(cnf_p, "w") as f:
            f.write(f"p cnf {nvars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        rc = subprocess.run([cadical, "-q", "--lrat=true", "--binary=false", cnf_p, lrat_p],
                            capture_output=True).returncode
        require_test(rc == 20, "Setup (6,2) UNSAT failed")
        lrat_lines = pathlib.Path(lrat_p).read_text().splitlines()

        bad_p = os.path.join(tmp, "bad1.lrat")
        pathlib.Path(bad_p).write_text("")
        expect_reject("L5.01 empty LRAT rejected",
                      subprocess.run([lrat_check, cnf_p, bad_p], capture_output=True).returncode != 0)

        bad_p2 = os.path.join(tmp, "bad2.lrat")
        pathlib.Path(bad_p2).write_text("\n".join(lrat_lines[:-1]) + "\n")
        expect_reject("L5.02 truncated LRAT rejected",
                      subprocess.run([lrat_check, cnf_p, bad_p2], capture_output=True).returncode != 0)

        bad_lines = list(lrat_lines)
        for idx, ln in enumerate(bad_lines):
            parts = ln.split()
            if len(parts) >= 4 and parts[1] != "d":
                bad_lines[idx] = parts[0] + " 1 0 0"
                break
        bad_p3 = os.path.join(tmp, "bad3.lrat")
        pathlib.Path(bad_p3).write_text("\n".join(bad_lines) + "\n")
        expect_reject("L5.03 corrupted LRAT lemma rejected",
                      subprocess.run([lrat_check, cnf_p, bad_p3], capture_output=True).returncode != 0)

        for t_i, drop_idx in enumerate([0, len(clauses) // 2, len(clauses) - 1], 4):
            tampered_cl = clauses[:drop_idx] + clauses[drop_idx + 1:]
            t_cnf = os.path.join(tmp, f"t{t_i}.cnf")
            with open(t_cnf, "w") as f:
                f.write(f"p cnf {nvars} {len(tampered_cl)}\n")
                for cl in tampered_cl:
                    f.write(" ".join(map(str, cl)) + " 0\n")
            expect_reject(f"L5.0{t_i} dropped CNF clause rejected by lrat-check",
                          subprocess.run([lrat_check, t_cnf, lrat_p], capture_output=True).returncode != 0)

        t_cnf7 = os.path.join(tmp, "t7.cnf")
        cl7 = copy.deepcopy(clauses)
        for ci, cl in enumerate(cl7):
            if len(cl) == 1:
                cl7[ci] = [-cl[0]]
                break
        with open(t_cnf7, "w") as f:
            f.write(f"p cnf {nvars} {len(cl7)}\n")
            for cl in cl7:
                f.write(" ".join(map(str, cl)) + " 0\n")
        expect_reject("L5.07 flipped SB unit literal rejected by lrat-check",
                      subprocess.run([lrat_check, t_cnf7, lrat_p], capture_output=True).returncode != 0)

        t_cnf8 = os.path.join(tmp, "t8.cnf")
        cl8 = [cl for cl in clauses if all(abs(lit) <= 105 for lit in cl)]
        with open(t_cnf8, "w") as f:
            f.write(f"p cnf {nvars} {len(cl8)}\n")
            for cl in cl8:
                f.write(" ".join(map(str, cl)) + " 0\n")
        expect_positive("L5.08 without partition clauses CNF is SAT (rc=10)",
                        subprocess.run([cadical, "-q", t_cnf8], capture_output=True).returncode == 10)

        nv5, cl5, _, _ = vml.build_airtight_cnf(5, 2)
        cnf5 = os.path.join(tmp, "n5_k2.cnf")
        lrat5 = os.path.join(tmp, "n5_k2.lrat")
        with open(cnf5, "w") as f:
            f.write(f"p cnf {nv5} {len(cl5)}\n")
            for cl in cl5:
                f.write(" ".join(map(str, cl)) + " 0\n")
        rc5 = subprocess.run([cadical, "-q", "--lrat=true", "--binary=false", cnf5, lrat5],
                             capture_output=True).returncode
        require_test(rc5 == 20, "Setup (5,2) UNSAT failed")
        bad5 = os.path.join(tmp, "bad5.lrat")
        pathlib.Path(bad5).write_text("999 0 1 0\n")
        expect_reject("L5.09 bogus (5,2) LRAT rejected",
                      subprocess.run([lrat_check, cnf5, bad5], capture_output=True).returncode != 0)

        expect_reject("L5.10 mismatched (5,2) LRAT on (6,2) CNF rejected",
                      subprocess.run([lrat_check, cnf_p, lrat5], capture_output=True).returncode != 0)

    # ------------------------------------------------------------------
    # Layer 6 (7 tests): Live Lean v4.36.0 kernel negative controls with exact diagnostics!
    # ------------------------------------------------------------------
    lake_bin = shutil.which("lake")
    require_test(bool(lake_bin), "Prerequisite `lake` not found on PATH")
    lean_dir = pathlib.Path(lean_work_dir).resolve() if lean_work_dir else (ROOT / "lean")
    require_test((lean_dir / ".lake/build").exists(),
                 f"Built Lean artifacts not found at {lean_dir}/.lake/build (pass --lean-work-dir)")

    lean_neg_tests = [
        ("L6.01 Lean rejects r2CertTree with onlyZero=false",
         "Not a definitional equality", """
import MaxLossCore.CertificateTree
open MaxLossCore
theorem bad : checkTree r2CertTree [(0, 0)] false = true := rfl
"""),
        ("L6.02 Lean rejects r2CertTree with empty env []",
         "Not a definitional equality", """
import MaxLossCore.CertificateTree
open MaxLossCore
theorem bad : checkTree r2CertTree [] true = true := rfl
"""),
        ("L6.03 Lean rejects tampered leaf with i0 = i1",
         "Not a definitional equality", """
import MaxLossCore.CertificateTree
open MaxLossCore
theorem bad : checkLeaf [(0, 0), (1, 0), (2, 0)] 0 0 2 1 1 1 = true := rfl
"""),
        ("L6.04 Lean rejects inflated critical boundary (324850+1)*d(4,8)^2 <= 246773*d(4,7)^2",
         "is false", """
import MaxLossCore.WitnessR2
open MaxLossCore
theorem bad : (alphaSqNum + 1) * sqDistNat 4 8 ≤ alphaSqDen * sqDistNat 4 7 := by
  decide
"""),
        ("L6.05 Lean rejects false 8/7 > sqrt(324850/246773) claim",
         "is false", """
import MaxLossCore.WitnessR2
open MaxLossCore
theorem bad : (alphaSqNum : ℕ) * 49 < alphaSqDen * 64 := by decide
"""),
        ("L6.06 Lean rejects bad 1D clustering claiming no_triple_deviates",
         "is false", """
import MaxLossCore.PositiveControls
open MaxLossCore
def c1DBad : Fin 9 → Fin 3 := fun _ => 0
def lossBad (i : Fin 9) : ℕ := (clusterOf c1DBad i).sup' ⟨i, mem_clusterOf c1DBad i⟩ (fun j => dist1DNat i j)
theorem bad : ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c →
    lossBad a ≤ max (dist1DNat a b) (dist1DNat a c) ∨
    lossBad b ≤ max (dist1DNat b a) (dist1DNat b c) ∨
    lossBad c ≤ max (dist1DNat c a) (dist1DNat c b) := by decide
"""),
        ("L6.07 Lean rejects bad 8-pt R^2 clustering claiming no_triple_deviates",
         "is false", """
import MaxLossCore.PositiveControls
open MaxLossCore
def c8Bad : Fin 8 → Fin 3 := fun _ => 0
def loss8Bad (i : Fin 8) : ℕ := (clusterOf c8Bad i).sup' ⟨i, mem_clusterOf c8Bad i⟩ (fun j => sqDistNat8 i j)
theorem bad : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
    loss8Bad a ≤ max (sqDistNat8 a b) (sqDistNat8 a c) ∨
    loss8Bad b ≤ max (sqDistNat8 b a) (sqDistNat8 b c) ∨
    loss8Bad c ≤ max (sqDistNat8 c a) (sqDistNat8 c b) := by decide
"""),
    ]
    with tempfile.TemporaryDirectory(prefix="mlc_lean_neg_") as ltmp:
        for idx, (label, expected_diag, src) in enumerate(lean_neg_tests):
            f = pathlib.Path(ltmp) / f"Neg{idx}.lean"
            f.write_text(src, encoding="utf-8")
            proc = subprocess.run(
                [lake_bin, "env", "lean", str(f)],
                cwd=str(lean_dir), capture_output=True, text=True
            )
            combined = proc.stdout + "\n" + proc.stderr
            expect_reject(
                f"{label} (rc={proc.returncode}, diag={expected_diag!r})",
                proc.returncode == 1 and (expected_diag in combined),
            )

    # ------------------------------------------------------------------
    # Layer 7 (8 tests): Full-artifact & audit-harness regression controls
    # ------------------------------------------------------------------
    # L7.01: Tampered JSON n=8 rejected by validate_json_schema
    d_bad_n = copy.deepcopy(data)
    d_bad_n["n"] = 8
    expect_raises("L7.01 tampered JSON n=8 rejected", lambda: ia.validate_json_schema(d_bad_n))

    # L7.02: Tampered JSON tree_max_depth=7 rejected by validate_json_schema
    d_bad_d = copy.deepcopy(data)
    d_bad_d["tree_max_depth"] = 7
    expect_raises("L7.02 tampered JSON tree_max_depth=7 rejected", lambda: ia.validate_json_schema(d_bad_d))

    # L7.03: Empty positive-control partition [] rejected
    expect_raises("L7.03 empty 1D partition [] rejected",
                  lambda: ia.audit_positive_controls(pts, [], data["pos_ctrl_first8_R2"]))

    # L7.04: Incomplete / overlapping 8-pt positive-control partition rejected
    expect_raises("L7.04 incomplete 8-pt partition rejected",
                  lambda: ia.audit_positive_controls(pts, data["pos_ctrl_1d_x_proj"], [[0, 1, 2], [2, 3, 4], [5, 6]]))

    # L7.05: Corrupted Lean CertificateTree.lean leaf rejected by parse_lean_cert_tree cross-check
    with tempfile.TemporaryDirectory(prefix="mlc_reg_") as rtmp:
        ct_copy = pathlib.Path(rtmp) / "CertificateTree.lean"
        ct_txt = (ROOT / "lean/MaxLossCore/CertificateTree.lean").read_text(encoding="utf-8")
        ct_mut = re.sub(r"\(\.leaf (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\)",
                        r"(.leaf \1 \2 \3 \4 \5 \1)", ct_txt, count=1)
        ct_copy.write_text(ct_mut, encoding="utf-8")
        parsed_mut = ia.parse_lean_cert_tree(ct_copy)
        expect_reject("L7.05 corrupted Lean CertificateTree leaf mismatches JSON", parsed_mut != tree)

    # L7.06: Underscore-embedded internal ID rejected by audit_hygiene (independent of manifest)
    with tempfile.TemporaryDirectory(prefix="mlc_hyg_") as htmp:
        hroot = pathlib.Path(htmp) / "rel"
        shutil.copytree(ROOT, hroot, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        bad_id = "foo_" + "dk" + "58" + "_bar"
        (hroot / "README.md").write_text((hroot / "README.md").read_text() + f"\n{bad_id}\n", encoding="utf-8")
        expect_raises("L7.06 underscore-embedded internal ID rejected by audit_hygiene",
                      lambda: ia.audit_hygiene(hroot, check_manifest=False))

    # L7.07: Symlink inside release tree rejected by audit_hygiene (independent of manifest)
    with tempfile.TemporaryDirectory(prefix="mlc_sym_") as stmp:
        sroot = pathlib.Path(stmp) / "rel"
        shutil.copytree(ROOT, sroot, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        os.symlink("/tmp", sroot / "ext_link")
        expect_raises("L7.07 symlink inside release tree rejected by audit_hygiene",
                      lambda: ia.audit_hygiene(sroot, check_manifest=False))

    # L7.08: python3 -O enforcement check: tampered audit STILL exits non-zero under -O!
    with tempfile.TemporaryDirectory(prefix="mlc_opt_") as otmp:
        oroot = pathlib.Path(otmp) / "rel"
        shutil.copytree(ROOT, oroot, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        jpath = oroot / "data/counterexample_r2_n9_k3.json"
        jd = json.loads(jpath.read_text(encoding="utf-8"))
        jd["alpha_sq_num"] += 1
        jpath.write_text(json.dumps(jd), encoding="utf-8")
        proc_opt = subprocess.run(
            [sys.executable, "-O", str(ROOT / "scripts/independent_audit.py"), str(oroot)],
            capture_output=True, text=True
        )
        expect_reject("L7.08 python3 -O still rejects tampered audit (rc != 0)", proc_opt.returncode != 0)

    # L7.09: JSON Boolean `false` replacing integer `0` in first leaf rejected by tree checker & strict_equal
    t_bool = mutate_first_leaf(tree, lambda x: (False, x[1], x[2], x[3], x[4], x[5]))
    ok_b, _, _ = ia.verify_tree_independent(t_bool, pts, P_num, Q_den)
    expect_reject("L7.09 JSON boolean false for int 0 in leaf rejected", (not ok_b) and (not ia.strict_equal(t_bool, tree)))

    # L7.10: Erroneous LP exponent matrix rejected by audit_lp_witness
    E_bad = [
        [None, 4, 2, 4, 1, 4, 4, 0, 3],
        [4, None, 3, 6, 0, 6, 6, 4, 5],
        [2, 3, None, 4, 2, 3, 3, 2, 6],
        [4, 6, 4, None, 3, 5, 5, 3, 6],
        [1, 0, 2, 3, None, 5, 5, 1, 0],
        [4, 6, 3, 5, 5, None, 0, 6, 4],
        [4, 6, 3, 5, 5, 0, None, 3, 4],
        [0, 4, 2, 3, 1, 6, 3, None, 3],
        [3, 5, 6, 6, 0, 4, 4, 3, None],
    ]
    expect_raises("L7.10 erroneous LP exponent matrix rejected by audit_lp_witness",
                  lambda: ia.audit_lp_witness(E_bad, tree))

    # L7.11: Unlisted extra .olean artifact rejected by audit_hygiene (independent of manifest)
    with tempfile.TemporaryDirectory(prefix="mlc_oln_") as tmp_oln:
        r_oln = pathlib.Path(tmp_oln) / "rel"
        shutil.copytree(ROOT, r_oln, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        (r_oln / "lean/stray.olean").write_bytes(b"")
        expect_raises("L7.11 extra .olean artifact rejected by audit_hygiene",
                      lambda: ia.audit_hygiene(r_oln, check_manifest=False))

    # L7.12: Forbidden external-project identifier in filename rejected by audit_hygiene
    with tempfile.TemporaryDirectory(prefix="mlc_ext_") as tmp_ext:
        r_ext = pathlib.Path(tmp_ext) / "rel"
        shutil.copytree(ROOT, r_ext, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        bad_fn = "note_" + "iea" + "15mw" + ".txt"
        (r_ext / bad_fn).write_text("benign", encoding="utf-8")
        expect_raises("L7.12 external-project ID in filename rejected by audit_hygiene",
                      lambda: ia.audit_hygiene(r_ext, check_manifest=False))

    # L7.13: Empty directory with internal ID AND unlisted benign file both rejected by audit_hygiene
    with tempfile.TemporaryDirectory(prefix="mlc_dir_") as tmp_dir:
        r_dir = pathlib.Path(tmp_dir) / "rel"
        shutil.copytree(ROOT, r_dir, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        (r_dir / ("empty_" + "dk" + "58")).mkdir()
        expect_raises("L7.13a empty dir with internal ID rejected by audit_hygiene",
                      lambda: ia.audit_hygiene(r_dir, check_manifest=False))
        (r_dir / ("empty_" + "dk" + "58")).rmdir()
        (r_dir / "unlisted_extra.txt").write_text("benign unlisted file", encoding="utf-8")
        # Also verify unlisted benign file rejected by manifest coverage check (count as single L7.13 check via manual assert-free call)
        unlisted_caught = False
        try:
            ia.audit_hygiene(r_dir, check_manifest=True)
        except ia.AuditFailure:
            unlisted_caught = True
        require_test(unlisted_caught, "L7.13b unlisted benign extra file rejected by manifest check")

    # L7.14 (positive sanity control): alternative valid 8-pt strict-all 1-core clustering accepted
    ia.audit_positive_controls(pts, data["pos_ctrl_1d_x_proj"], [[0, 3, 6], [1, 4, 7], [2, 5]])
    expect_positive("L7.14 valid 8-pt core clustering [[0,3,6],[1,4,7],[2,5]] accepted", True)

    # L7.15 (M2 regression): adversarial decimal token 1.14734126809923428 that rounds inside
    # 1e-9 in IEEE-754 float64 but lies outside 1e-9 in exact decimal arithmetic MUST be rejected!
    raw_json_txt = (ROOT / "data/counterexample_r2_n9_k3.json").read_text(encoding="utf-8")
    adv_txt, n_sub = re.subn(r'"alpha_float":\s*[0-9.]+', '"alpha_float": 1.14734126809923428', raw_json_txt, count=1)
    require_test(n_sub == 1, "Failed to inject adversarial alpha_float token")
    expect_raises("L7.15 adversarial float64-rounding decimal token rejected by exact Decimal check",
                  lambda: ia.validate_json_schema(ia.load_json_exact(adv_txt)))

    total = neg_passed + pos_passed
    require_test(neg_passed == 85 and pos_passed == 2 and total == 87,
                 f"Expected 87 controls (85 neg + 2 pos), got {total} ({neg_passed} neg + {pos_passed} pos)")
    print(f"=== HETEROGENEOUS CONTROL SUITE: ALL {total}/87 PASSED ({neg_passed} negative-control tamper rejections + {pos_passed} positive sanity controls) ===")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-work-dir", type=str, default=None, help="Built Lean workspace directory")
    args = ap.parse_args()
    run_all(lean_work_dir=args.lean_work_dir)
