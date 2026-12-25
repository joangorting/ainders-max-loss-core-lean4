/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MaxLossCore.Definitions
public import MaxLossCore.WitnessR2
public import MaxLossCore.UniversalTheory
public import MaxLossCore.PositiveControls
import MaxLossCore.CertificateTree

/-!
# Solution: Complete Lean 4.36.0 Formalization of Maximum-Loss Core Non-Existence in ℝ²

Re-exports all four headline theorems unconditionally (`0 sorry`, `0 axiom`, `0 native_decide`,
`0 Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
1. `disproof_open_question_1_r2`: Strengthened planar integer counterexample to Open Question 1
   (Caragiannis, Micha, Shah, NeurIPS 2024; first resolved in the negative by Bredereck, Deltl,
   Kellerhals, and Peters, arXiv:2511.19107, Nov 2025) in `ℝ²` (`n = 9`, `k = 3`, pairwise-distinct
   integer lattice points forming a strict metric, empty `1`-core and empty `α`-core for every
   `α ∈ [0, √(324850 / 246773))` ≈ `1.147341`, under both strict-all and weak-plus-one-strict
   blocking, and for both `Fin 9 → Fin 3` and explicit `KPartition 9 3`). Exact-endpoint counts at
   `α = √(324850 / 246773)` are verified externally in exact rational arithmetic.
2. `universal_small_tau_core_existence`: For ALL `n ≥ 1`, `k ≥ 1` with `k = 1` or `n ≤ 2k` (and in
   particular `1 ≤ n ≤ 4`), and ALL symmetric non-negative dissimilarities `d` with `d(i, i) = 0`,
   a strict-all `1`-core exists.
3. `exact_strict_order_and_mindiam_reduction`: Any empty strict-all `1`-core dissimilarity reduces
   exactly (via lexicographic tie-breaking + vertex relabeling) to a strict edge-order satisfying
   the five min-diameter symmetry-breaking predicates `(SB1)–(SB5)`.
4. `positive_controls_1d_and_8pt`: Bundles both strict-all `1`-core positive controls: the 1D
   `x`-projection of `ptsR2` (`pos_control_1d_x_proj`) and the 8-point `ℝ²` sub-instance obtained
   by deleting `p₈` (`pos_control_first8_r2`).
-/

@[expose] public section

namespace MaxLossCore

/-- **Headline Theorem 1 (Disproof of Open Question 1 & Sharp α-Core Emptiness in ℝ²):** -/
theorem disproof_open_question_1_r2 :
    IsStrictMetric distR2 ∧
    (∀ c : Fin 9 → Fin 3, ¬ InCore distR2 c) ∧
    (∀ α : ℝ, 0 ≤ α → α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ) →
      (∀ c : Fin 9 → Fin 3, ¬ InAlphaCore distR2 α c) ∧
      (∀ c : Fin 9 → Fin 3, ¬ InWeakAlphaCore distR2 α c) ∧
      (∀ P : KPartition 9 3, ¬ InAlphaCorePart distR2 α P)) :=
  ⟨distR2_isStrictMetric, r2_n9_k3_empty_core, fun _ hα0 hα =>
    ⟨r2_n9_k3_empty_alpha_core hα0 hα,
     r2_n9_k3_empty_weak_alpha_core hα0 hα,
     r2_n9_k3_empty_partition_alpha_core hα0 hα⟩⟩

/-- **Headline Theorem 2 (Universal Existence for `k = 1` or `n ≤ 2k`):** -/
theorem universal_small_tau_core_existence :
    (∀ (n : ℕ), 0 < n → ∀ d : Fin n → Fin n → ℝ, ∃ c : Fin n → Fin 1, InCore d c) ∧
    (∀ (n k : ℕ), 0 < n → 0 < k → n ≤ 2 * k →
      ∀ d : Fin n → Fin n → ℝ, IsSymDissim d → ∃ c : Fin n → Fin k, InCore d c) ∧
    (∀ (n k : ℕ), 0 < n → n ≤ 4 → 0 < k →
      ∀ d : Fin n → Fin n → ℝ, IsSymDissim d → ∃ c : Fin n → Fin k, InCore d c) :=
  ⟨fun _ hn d => core_exists_k_eq_one hn d,
   fun n k hn hk h2k d hd => core_exists_n_le_two_k n hn k hk h2k d hd,
   fun _ _ hn hn4 hk _ hd => core_exists_n_le_four hn hn4 hk hd⟩

/-- **Headline Theorem 3 (Exact Reduction to Min-Diameter Symmetry-Broken Strict Edge Orders):** -/
theorem exact_strict_order_and_mindiam_reduction {n k τ : ℕ}
    (hτ3 : 3 ≤ τ) (hτn : τ ≤ n)
    {d : Fin n → Fin n → ℝ} (hd : IsSymDissim d)
    (hempty : ∀ c : Fin n → Fin k, ¬ InCore d c) :
    ∃ w : Fin n → Fin n → ℕ,
      IsStrictEdgeOrder w ∧
      SatisfiesMinDiamSB τ hτ3 hτn w ∧
      (∀ c : Fin n → Fin k, ¬ InCore (fun i j => (w i j : ℝ)) c) := by
  obtain ⟨w0, hw0, hempty0⟩ := strict_order_reduction hd hempty
  obtain ⟨π, hwπ, hsb⟩ := mindiam_wlog_reduction hτ3 hτn hw0
  exact ⟨fun i j => w0 (π i) (π j), hwπ, hsb, empty_core_perm (fun i j => (w0 i j : ℝ)) π hempty0⟩

/-- **Headline Theorem 4 (Positive Controls: 1D Projection & 8-Point Sub-Instance):** -/
theorem positive_controls_1d_and_8pt :
    IsMetric dist1D ∧ InCore dist1D c1D ∧ InCore distR2_8 cR2_8 :=
  ⟨euclidDist1_isMetric (fun i => (ptsR2 i).1), pos_control_1d_x_proj, pos_control_first8_r2⟩

end MaxLossCore
