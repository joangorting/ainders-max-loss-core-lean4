#!/usr/bin/env bash
# End-to-end read-only 7-gate deterministic verification pipeline for:
#   "Maximum-Loss Core Emptiness in the Euclidean Plane: Exact Agent Minimality,
#    Explicit Planar alpha-Core Lower Bound, and Machine-Checked Lean 4 Verification"
#
# Never modifies files inside this release directory (all Lean builds and PDF checks
# execute in a temporary workspace; exact MANIFEST.sha256 coverage & digests are
# verified both before and after).
#
#   [0/7] Initial exact MANIFEST.sha256 coverage + SHA-256 integrity check
#   [1/7] Isolated clean Lean v4.36.0 build (`lake --wfail build MaxLossCore Solution`)
#   [2/7] Axiom audit (`CheckAxioms.lean`: strictly [propext, Classical.choice, Quot.sound])
#   [3/7] Lean kernel replay (`leanchecker --fresh Solution`)
#   [4/7] External Rust kernels (`leanexport` -> `nanoda_bin` + `con-ron --verified --jobs=2`)
#   [5/7] Zero-dependency Python exact rational auditor (`python3 -O -B scripts/independent_audit.py`)
#   [6/7] 87-test heterogeneous control suite (`python3 -O -B scripts/tamper_tests.py`: 85 neg + 2 pos)
#   [7/7] All 7 SAT+LRAT minimality proofs (incl. (9,4)) & 2-pass Tectonic PDF check (both logs!)
#   [END] Final exact MANIFEST.sha256 coverage + SHA-256 check (confirms read-only immutability)
set -euo pipefail

export ELAN_HOME="${ELAN_HOME:-${HOME}/.elan}"
export PATH="${ELAN_HOME}/toolchains/leanprover--lean4---v4.36.0/bin:${HOME}/.local/bin:/opt/homebrew/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
CONRON_JOBS="${CONRON_JOBS:-2}"
SKIP_LRAT="${SKIP_LRAT:-0}"
LAKE_PACKAGES_DIR="${LAKE_PACKAGES_DIR:-}"

ROOT="$(cd "$(dirname "$0")" && pwd -P)"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/max_loss_core_verify.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

for tool in lean lake leanchecker leanexport nanoda_bin con-ron cadical lrat-check tectonic python3 shasum; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "ERROR: Required prerequisite \`$tool\` not found on PATH" >&2
    exit 1
  fi
done

verify_manifest_exact() {
  (cd "$ROOT" && shasum -a 256 -c MANIFEST.sha256)
  python3 -O -B - "$ROOT" <<'PY'
import os, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
manifest_paths = set()
for ln in (root / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
    if not ln.strip():
        continue
    m = re.fullmatch(r"[0-9a-f]{64}  (.+)", ln)
    if not m:
        sys.exit(f"ERROR: Malformed MANIFEST.sha256 line: {ln!r}")
    manifest_paths.add(m.group(1))
actual_paths = set()
for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
    dp = pathlib.Path(dirpath)
    if dp != root and not (dirnames or filenames):
        sys.exit(f"ERROR: Empty directory in release: {dp.relative_to(root)}")
    for d in dirnames:
        if (dp / d).is_symlink():
            sys.exit(f"ERROR: Symlink directory in release: {(dp / d).relative_to(root)}")
    for fn in filenames:
        f = dp / fn
        if f.is_symlink():
            sys.exit(f"ERROR: Symlink file in release: {f.relative_to(root)}")
        rel = str(f.relative_to(root))
        if rel != "MANIFEST.sha256":
            actual_paths.add(rel)
extra = actual_paths - manifest_paths
missing = manifest_paths - actual_paths
if extra or missing:
    sys.exit(f"ERROR: Manifest coverage mismatch! extra={sorted(extra)} missing={sorted(missing)}")
print(f"EXACT MANIFEST COVERAGE PASS: {len(actual_paths)}/{len(manifest_paths)} files, 0 unlisted, 0 empty dirs, 0 symlinks")
PY
}

echo "=== Toolchain Provenance ==="
echo "lean:        $(command -v lean) ($(lean --version))"
echo "lake:        $(command -v lake) ($(lake --version))"
echo "leanchecker: $(command -v leanchecker)"
echo "leanexport:  $(command -v leanexport)"
echo "nanoda_bin:  $(command -v nanoda_bin)"
echo "con-ron:     $(command -v con-ron)"
echo "cadical:     $(command -v cadical)"
echo "lrat-check:  $(command -v lrat-check)"
echo "tectonic:    $(command -v tectonic)"

echo ""
echo "=== [0/7] Initial exact MANIFEST.sha256 verification ==="
verify_manifest_exact

echo ""
echo "=== [1/7] Isolated clean Lean v4.36.0 build (lake --wfail build MaxLossCore Solution) ==="
LEAN_WORK="$TMP_DIR/lean_work"
cp -R "$ROOT/lean" "$LEAN_WORK"
if [ -n "$LAKE_PACKAGES_DIR" ]; then
  mkdir -p "$LEAN_WORK/.lake"
  ln -s "$LAKE_PACKAGES_DIR" "$LEAN_WORK/.lake/packages"
fi
(cd "$LEAN_WORK" && /usr/bin/time -l lake --wfail build MaxLossCore Solution) > "$TMP_DIR/build.log" 2>&1
grep -E "Built|completed|real|maximum resident" "$TMP_DIR/build.log"

echo ""
echo "=== [2/7] Axiom audit (CheckAxioms.lean) ==="
(cd "$LEAN_WORK" && lake env lean CheckAxioms.lean) > "$TMP_DIR/axioms.log" 2>&1
cat "$TMP_DIR/axioms.log"
python3 -O -B - "$TMP_DIR/axioms.log" <<'PY'
import pathlib, re, sys
txt = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
expected = {
    "MaxLossCore.disproof_open_question_1_r2",
    "MaxLossCore.universal_small_tau_core_existence",
    "MaxLossCore.exact_strict_order_and_mindiam_reduction",
    "MaxLossCore.positive_controls_1d_and_8pt",
    "MaxLossCore.exists_dev_ge_iff_eq",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {}
for ln in txt.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln.strip())
    if m:
        found[m.group(1)] = {x.strip() for x in m.group(2).split(",") if x.strip()}
if set(found.keys()) != expected:
    sys.exit(f"ERROR: Axiom theorem mismatch: {sorted(found.keys())}")
for k, v in found.items():
    if not v.issubset(allowed):
        sys.exit(f"ERROR: Disallowed axioms in {k}: {sorted(v - allowed)}")
print("AXIOM AUDIT PASS: all 5 audited exports (4 headline theorems + exists_dev_ge_iff_eq) use only standard axioms")
PY

echo ""
echo "=== [3/7] Lean kernel replay (leanchecker --fresh Solution) ==="
(cd "$LEAN_WORK" && /usr/bin/time -l lake env leanchecker --fresh Solution) > "$TMP_DIR/leanchecker.log" 2>&1
grep -E "real|maximum resident|peak memory" "$TMP_DIR/leanchecker.log" || true
echo "LEANCHECKER PASS"

echo ""
echo "=== [4/7] External Rust kernels (nanoda_bin + con-ron --verified --jobs=$CONRON_JOBS) ==="
(cd "$LEAN_WORK" && /usr/bin/time -l lake env leanexport Solution -- \
  MaxLossCore.disproof_open_question_1_r2 \
  MaxLossCore.universal_small_tau_core_existence \
  MaxLossCore.exact_strict_order_and_mindiam_reduction \
  MaxLossCore.positive_controls_1d_and_8pt \
  MaxLossCore.exists_dev_ge_iff_eq \
  > "$TMP_DIR/solution.ndjson") 2> "$TMP_DIR/export.time"
grep -E "real|maximum resident" "$TMP_DIR/export.time"

cat > "$TMP_DIR/nanoda.json" <<JSON
{
  "export_file_path": "$TMP_DIR/solution.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSON
/usr/bin/time -l nanoda_bin "$TMP_DIR/nanoda.json" > "$TMP_DIR/nanoda.log" 2>&1
grep -E "Checked|axiom|real|maximum resident" "$TMP_DIR/nanoda.log"
grep -q "Checked .* declarations with no errors" "$TMP_DIR/nanoda.log"
echo "NANODA PASS"

/usr/bin/time -l con-ron --verified --jobs="$CONRON_JOBS" "$TMP_DIR/solution.ndjson" > "$TMP_DIR/conron.log" 2>&1
grep -E "con-ron:|real|maximum resident" "$TMP_DIR/conron.log"
grep -q "con-ron: accepted .* declarations (--verified)" "$TMP_DIR/conron.log"
echo "CON-RON PASS"

echo ""
echo "=== [5/7] Zero-dependency Python exact rational auditor (python3 -O -B) ==="
python3 -O -B "$ROOT/scripts/independent_audit.py" "$ROOT"

echo ""
echo "=== [6/7] 87-test heterogeneous control suite: 85 negative + 2 positive (python3 -O -B) ==="
python3 -O -B "$ROOT/scripts/tamper_tests.py" --lean-work-dir "$LEAN_WORK"

echo ""
echo "=== [7/7] All 7 SAT+LRAT minimality proofs (incl. (9,4)) & 2-pass Tectonic PDF check ==="
if [ "$SKIP_LRAT" = "1" ]; then
  echo "SKIP_LRAT=1 set; skipping live SAT+LRAT regeneration."
else
  python3 -O -B "$ROOT/scripts/verify_minimality_lrat.py" --include-9-4 --receipt "$TMP_DIR/lrat_receipts.json"
fi

PDF_TMP="$TMP_DIR/pdf_check"
mkdir -p "$PDF_TMP"
cp "$ROOT/paper/max_loss_core_disproof.tex" "$PDF_TMP/"
(
  cd "$PDF_TMP"
  SOURCE_DATE_EPOCH=1766620800 tectonic -X compile --keep-logs max_loss_core_disproof.tex > "$TMP_DIR/tec1.out" 2>&1
  cp max_loss_core_disproof.log "$TMP_DIR/tec1.log"
  h1="$(shasum -a 256 max_loss_core_disproof.pdf | awk '{print $1}')"
  SOURCE_DATE_EPOCH=1766620800 tectonic -X compile --keep-logs max_loss_core_disproof.tex > "$TMP_DIR/tec2.out" 2>&1
  cp max_loss_core_disproof.log "$TMP_DIR/tec2.log"
  h2="$(shasum -a 256 max_loss_core_disproof.pdf | awk '{print $1}')"
  href="$(shasum -a 256 "$ROOT/paper/max_loss_core_disproof.pdf" | awk '{print $1}')"
  if grep -iE "warning:|overfull|underfull" "$TMP_DIR/tec1.log" "$TMP_DIR/tec2.log"; then
    echo "ERROR: LaTeX warnings or overfull hboxes detected in compilation logs!" >&2
    exit 1
  fi
  if [ "$h1" != "$h2" ] || [ "$h1" != "$href" ]; then
    echo "ERROR: PDF determinism mismatch! h1=$h1 h2=$h2 ref=$href" >&2
    exit 1
  fi
  echo "PDF DETERMINISM PASS (both logs: 0 warnings, 0 overfull hboxes; 2/2 bit-exact SHA-256 = $h1)"
)

echo ""
echo "=== [END] Final exact MANIFEST.sha256 verification (confirming read-only immutability) ==="
verify_manifest_exact

echo ""
if [ "$SKIP_LRAT" = "1" ]; then
  echo "=== REDUCED VERIFICATION PASSED (6/7 GATES + PDF + EXACT MANIFEST; LIVE SAT+LRAT OMITTED VIA SKIP_LRAT=1) ==="
else
  echo "=== ALL 7/7 VERIFICATION GATES + EXACT MANIFEST PASSED ==="
fi
