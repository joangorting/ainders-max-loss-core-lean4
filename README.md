# Maximum-Loss Core Emptiness in the Euclidean Plane: Exact Minimality, Explicit Planar Lower Bound, and Lean 4 Verification

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark ([ORCID 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))  
**License:** MIT

This repository contains a self-contained, machine-checked Lean `v4.36.0` proof, SAT/LRAT minimality verification scripts, zero-dependency Python exact rational auditor, 87-test heterogeneous control suite, and paper building on **Open Question 1** of Ioannis Caragiannis, Evi Micha, and Nisarg Shah (*NeurIPS 2024*, `arXiv:2410.23273v1`):

> *"For the maximum loss, does there always exist a clustering in the core?"*

**Prior resolution:** Robert Bredereck, Eva Deltl, Leon Kellerhals, and Jannik Peters (*"The Core in Max-Loss Non-Centroid Clustering Can Be Empty"*, `arXiv:2511.19107v1`, November 2025) first answered Open Question 1 in the negative proving that for every $k \ge 3$ there exists a non-Euclidean (pseudo-)metric space with $n \ge 9$ agents ($k \mid n$) whose $\alpha$-core is empty for all $\alpha < 2^{1/5} \approx 1.1487$ and a computer-aided 9-agent planar Euclidean example (with coincident floating-point coordinates) reporting $\alpha$-core emptiness for $\alpha < 1.138$. (Exact evaluation of their printed Appendix A coordinates admits one unordered strict-all $1$-core partition; negating the printed $y$-coordinate of $b$ recovers their reported bound $\approx 1.13857 > 1.138$.)

## Headline Contributions & Verification Scope

1. **Exact Agent Minimality ($n^* = 9$ for Strict-All Blocking):**
   For every $1 \le n \le 8$, every $k \ge 1$, and every symmetric non-negative dissimilarity $d : N \times N \to \mathbb{R}_{\ge 0}$ with $d(i,i) = 0$ (allowing arbitrary ties and without requiring the triangle inequality), a strict-all $1$-core clustering **always** exists:
   - **Lean `v4.36.0` formalized:** $k = 1$ ($n \ge 1$), $n \le 2k$ ($k \ge 1$), exact tie-breaking, `exists_dev_ge_iff_eq`, and airtight min-diameter WLOG symmetry-breaking `(SB1)–(SB5)` (`MaxLossCore/UniversalTheory.lean`).
   - **External SAT+LRAT proofs:** All six remaining pairs $(5,2), (6,2), (7,2), (7,3), (8,3), (8,2)$, plus $(9,4)$ (11,051 canonical partitions), proved UNSAT via `CaDiCaL` ASCII LRAT proofs independently verified by `lrat-check`. (At $n = 9$, $(9, 2)$ remains open.)
2. **Strengthened Strictly-Positive Integer Witness in $\mathbb{R}^2$ & Witness-Sharp $\alpha$-Core Threshold:**
   Nine **pairwise-distinct** integer lattice points $p_0, \dots, p_8 \in \mathbb{Z}^2 \subset \mathbb{R}^2$ ($d(i,j) > 0$ for $i \ne j$, zero floating-point rounding) with $k = 3$ raise the planar lower bound from $\approx 1.13857$ to the exact algebraic threshold
   $$\alpha^* = \sqrt{\frac{324{,}850}{246{,}773}} \approx 1.1473412691 > \frac{1147}{1000} > \frac{8}{7},$$
   exact (sharp) for our published nine-point configuration and within $0.12\%$ of both our fixed-certificate LP optimum and the $2^{1/5}$ general-metric lower bound of Bredereck et al.:
   - **Lean `v4.36.0` formalized (`lean/Solution.lean`):** Strict Euclidean metricity, empty $1$-core, and empty strict-all & weak-plus-one-strict $\alpha$-cores for every $\alpha \in [0, \alpha^*)$ across all $3^9 = 19{,}683$ labeled $3$-clusterings (and explicit `KPartition 9 3`).
   - **Exact rational computation (`scripts/independent_audit.py`):** Exact endpoint at $\alpha = \alpha^*$ (precisely **90 labeled / 15 unordered** strict-all $\alpha^*$-core clusterings — 11 weak-blocked by $\{0,4,8\}$ and 4 by $\{1,4,8\}$ — vs. **0** weak-plus-one-strict), the 4-point 1D weak-blocking distinction $\{0,1,2,4\}$ with $k=2$ (8 strict-all vs. 0 weak-plus-one-strict), and the 7-level LP attainment metric $d(i,j) = 2^{E_{ij}/5}$ attaining $2^{1/5}$ on our 346-leaf certificate.
3. **Positive Controls in Pure Lean `v4.36.0` (`MaxLossCore/PositiveControls.lean`):**
   - Projecting $p_0,\dots,p_8$ onto their $x$-coordinates in $\mathbb{R}^1$ admits an explicit strict-all $1$-core $3$-clustering `({0,4,7,8}, {1,2,3}, {5,6})`.
   - Deleting $p_8 = (204, 826)$ leaves eight points in $\mathbb{R}^2$ admitting an explicit strict-all $1$-core $3$-clustering `({0,1,4,7}, {2,3,5}, {6})`.

## Prerequisites & Verification

**Prerequisites on `PATH`:**
- Lean `v4.36.0` toolchain: `lean`, `lake`, `leanchecker`, `leanexport`
- External Rust Lean kernels: `nanoda_bin`, `con-ron`
- SAT / LRAT proof tools: `cadical`, `lrat-check`
- Typesetting & scripting: `tectonic`, `python3` (stdlib only), `shasum`

Run the complete read-only 7-gate verification pipeline (exact manifest coverage + SHA-256 check before & after, isolated temporary Lean `v4.36.0` build with zero writes to this directory, 4 Lean verification runs across 3 distinct kernel implementations [`lake`, `leanchecker`, `nanoda_bin`, `con-ron`], axiom audit, zero-dependency Python exact rational auditor over all 9,172,278 assignment–coalition pairs plus LP witness & 1D line check under `python3 -O -B`, 87-test heterogeneous control suite [85 negative-control tamper rejections + 2 positive sanity controls] under `python3 -O -B`, all 7 live SAT+LRAT minimality proofs including `(9, 4)`, and 2-pass deterministic Tectonic PDF check validating both logs):

```bash
./verify_all.sh
```

Options:
- `LAKE_PACKAGES_DIR=/path/to/prebuilt/.lake/packages ./verify_all.sh`: reuse a prebuilt Mathlib `v4.36.0` package directory inside the temporary build workspace (no network fetch needed; this release directory remains strictly read-only).
- `SKIP_LRAT=1 ./verify_all.sh`: reduced verification mode skipping live SAT+LRAT regeneration during rapid re-checks (explicitly reported in the final banner).

## Directory Layout

- `data/counterexample_r2_n9_k3.json`: Exact 9-point $\mathbb{Z}^2$ witness, $\alpha^2 = 324850/246773$, 346-leaf decision tree, and positive controls.
- `lean/`: Clean source-only Lean `v4.36.0` formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only; no `.lake` artifacts or symlinks).
- `scripts/independent_audit.py`: Zero-dependency stdlib-only Python exact auditor (zero floats in any decision, immune to `python3 -O`, enforces exact manifest coverage).
- `scripts/tamper_tests.py`: 87-test heterogeneous control suite across 7 layers (85 negative-control tamper rejections + 2 positive sanity controls, immune to `python3 -O`).
- `scripts/verify_minimality_lrat.py`: Deterministic `CaDiCaL` + `lrat-check` minimality verifier for all 7 UNSAT cases `(5,2), (6,2), (7,2), (7,3), (8,3), (8,2), (9,4)`.
- `paper/max_loss_core_disproof.tex`, `paper/max_loss_core_disproof.pdf`: Paper compiled deterministically by Tectonic (`0` warnings, `0` overfull hboxes).
- `MANIFEST.sha256`: Complete SHA-256 manifest of every non-manifest file in this release (exact coverage enforced by `verify_all.sh` and `scripts/independent_audit.py`).

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
