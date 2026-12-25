/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MaxLossCore.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit 9-Point 2D Euclidean Counterexample Witness

Nine pairwise-distinct integer lattice points in `ℤ² ⊂ ℝ²` with `k = 3` clusters
whose maximum-loss `α`-core is empty for every `α ∈ [1, √(324850 / 246773))`
(`√(324850 / 246773) ≈ 1.1473412691 > 1147 / 1000 > 8 / 7`).
-/

@[expose] public section

namespace MaxLossCore

/-- The 9 explicit integer lattice points in `ℤ²`. -/
def ptsZ2 : Fin 9 → ℤ × ℤ
  | ⟨0, _⟩ => (313, -30)
  | ⟨1, _⟩ => (1313, -30)
  | ⟨2, _⟩ => (-354, -364)
  | ⟨3, _⟩ => (-893, -1504)
  | ⟨4, _⟩ => (789, 437)
  | ⟨5, _⟩ => (-971, 501)
  | ⟨6, _⟩ => (-972, 501)
  | ⟨7, _⟩ => (571, -339)
  | ⟨8, _⟩ => (204, 826)

/-- Embedding of the 9 integer lattice points into the Euclidean plane `ℝ²`. -/
def ptsR2 (i : Fin 9) : ℝ × ℝ := ((ptsZ2 i).1, (ptsZ2 i).2)

/-- Exact squared Euclidean distance in `ℕ` between agents `i` and `j`. -/
def sqDistNat (i j : Fin 9) : ℕ :=
  ((ptsZ2 i).1 - (ptsZ2 j).1).natAbs ^ 2 + ((ptsZ2 i).2 - (ptsZ2 j).2).natAbs ^ 2

/-- Standard Euclidean distance `‖ptsR2 i - ptsR2 j‖₂` in `ℝ²`. -/
noncomputable def distR2 (i j : Fin 9) : ℝ := euclidDist2 (ptsR2 i) (ptsR2 j)

/-- Exact numerator `P` of the certified `α² < P / Q` threshold (`√(324850/246773) ≈ 1.147341`). -/
def alphaSqNum : ℕ := 324850

/-- Exact denominator `Q` of the certified `α² < P / Q` threshold. -/
def alphaSqDen : ℕ := 246773

lemma ptsZ2_injective : Function.Injective ptsZ2 := by
  have h : ∀ i j : Fin 9, ptsZ2 i = ptsZ2 j → i = j := by decide
  exact fun i j hij => h i j hij

lemma ptsR2_injective : Function.Injective ptsR2 := by
  intro i j h
  apply ptsZ2_injective
  have h1 : ((ptsZ2 i).1 : ℝ) = ((ptsZ2 j).1 : ℝ) := congrArg Prod.fst h
  have h2 : ((ptsZ2 i).2 : ℝ) = ((ptsZ2 j).2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- `distR2` is a bona fide strict Euclidean metric on `Fin 9` (all 9 points pairwise distinct). -/
theorem distR2_isStrictMetric : IsStrictMetric distR2 :=
  euclidDist2_isStrictMetric ptsR2 ptsR2_injective

lemma sqDistNat_cast (i j : Fin 9) :
    (sqDistNat i j : ℝ) = ((ptsR2 i).1 - (ptsR2 j).1) ^ 2 + ((ptsR2 i).2 - (ptsR2 j).2) ^ 2 := by
  unfold sqDistNat ptsR2
  simp

lemma distR2_eq_sqrt_sqDistNat (i j : Fin 9) :
    distR2 i j = Real.sqrt (sqDistNat i j : ℝ) := by
  unfold distR2 euclidDist2
  rw [sqDistNat_cast]

lemma sqDistNat_pos_of_ne {i j : Fin 9} (hne : i ≠ j) : 0 < sqDistNat i j := by
  have hpos : 0 < distR2 i j := distR2_isStrictMetric.pos_of_ne i j hne
  rw [distR2_eq_sqrt_sqDistNat] at hpos
  have h0 : (0 : ℝ) < (sqDistNat i j : ℝ) := Real.sqrt_pos.mp hpos
  exact_mod_cast h0

/-- Exact rational-to-real bridge: a single non-strict `ℕ` inequality
`alphaSqNum * sqDistNat i j ≤ alphaSqDen * sqDistNat i m` with `i ≠ m` implies the strict
real inequality `α * distR2 i j < distR2 i m` for EVERY `α ≥ 0` with `α² < alphaSqNum / alphaSqDen`. -/
lemma alpha_mul_distR2_lt {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ))
    {i j m : Fin 9} (him : i ≠ m)
    (hnat : alphaSqNum * sqDistNat i j ≤ alphaSqDen * sqDistNat i m) :
    α * distR2 i j < distR2 i m := by
  rw [distR2_eq_sqrt_sqDistNat, distR2_eq_sqrt_sqDistNat]
  have hm_pos : (0 : ℝ) < (sqDistNat i m : ℝ) := by exact_mod_cast sqDistNat_pos_of_ne him
  have hQ : (0 : ℝ) < (alphaSqDen : ℝ) := by unfold alphaSqDen; norm_num
  have hnatR : (alphaSqNum : ℝ) * (sqDistNat i j : ℝ) ≤ (alphaSqDen : ℝ) * (sqDistNat i m : ℝ) := by
    exact_mod_cast hnat
  have hsq_lt : α ^ 2 * (sqDistNat i j : ℝ) < (sqDistNat i m : ℝ) := by
    by_cases hij : sqDistNat i j = 0
    · rw [hij]; simp [hm_pos]
    · have hj_pos : (0 : ℝ) < (sqDistNat i j : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hij
      have h1 : α ^ 2 * (sqDistNat i j : ℝ) <
          ((alphaSqNum : ℝ) / (alphaSqDen : ℝ)) * (sqDistNat i j : ℝ) :=
        mul_lt_mul_of_pos_right hα hj_pos
      have h2 : ((alphaSqNum : ℝ) / (alphaSqDen : ℝ)) * (sqDistNat i j : ℝ) ≤
          (sqDistNat i m : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hQ]
        linarith
      exact lt_of_lt_of_le h1 h2
  have hlhs_eq : α * Real.sqrt (sqDistNat i j : ℝ) = Real.sqrt (α ^ 2 * (sqDistNat i j : ℝ)) := by
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0]
  rw [hlhs_eq]
  exact Real.sqrt_lt_sqrt (by positivity) hsq_lt

end MaxLossCore
