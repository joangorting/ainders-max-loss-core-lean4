/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MaxLossCore.WitnessR2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Positive Controls in Pure Lean v4.36.0

Two concrete positive-control theorems on our exact 9-point `ℝ²` witness `ptsR2`:
1. **1D Projection Control (`pos_control_1d_x_proj`)**: projecting `ptsR2` onto its `x`-coordinate
   in `ℝ¹` yields an explicit `1`-core `3`-clustering (confirming Caragiannis–Micha–Shah's
   1D line existence theorem on our exact instance).
2. **8-Point Sub-Instance Control (`pos_control_first8_r2`)**: removing just the single point
   `p₈ = (204, 826)` from `ptsR2` leaves 8 points in `ℝ²` that immediately admit an explicit
   `1`-core `3`-clustering (directly illustrating exact minimality `n* = 9`).
-/

@[expose] public section

namespace MaxLossCore

/-! ### Positive Control 1: `x`-projection of `ptsR2` onto `ℝ¹` -/

/-- Exact integer `x`-distance between agents `i` and `j` of `ptsZ2`. -/
def dist1DNat (i j : Fin 9) : ℕ := ((ptsZ2 i).1 - (ptsZ2 j).1).natAbs

/-- Standard 1D Euclidean distance on the `x`-projection of `ptsR2`. -/
noncomputable def dist1D (i j : Fin 9) : ℝ := euclidDist1 (ptsR2 i).1 (ptsR2 j).1

lemma dist1D_eq_cast (i j : Fin 9) : dist1D i j = (dist1DNat i j : ℝ) := by
  unfold dist1D euclidDist1 dist1DNat ptsR2
  dsimp only
  rw [← Int.cast_sub, ← Int.cast_abs]
  simp

/-- Explicit `3`-clustering of the 9 `x`-projected points: `{0,4,7,8}, {1,2,3}, {5,6}`. -/
def c1D : Fin 9 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => 0

/-- Precomputed exact 1D maximum cluster loss for each agent under `c1D` (in `ℕ`). -/
def loss1DNat (i : Fin 9) : ℕ :=
  (clusterOf c1D i).sup' ⟨i, mem_clusterOf c1D i⟩ (fun j => dist1DNat i j)

lemma maxLoss_c1D_eq (i : Fin 9) :
    maxLoss dist1D i (clusterOf c1D i) (mem_clusterOf c1D i) = (loss1DNat i : ℝ) := by
  apply le_antisymm
  · rw [maxLoss_le_iff]
    intro j hj
    rw [dist1D_eq_cast]
    exact_mod_cast Finset.le_sup' (f := fun j => dist1DNat i j) hj
  · have hmem := Finset.exists_mem_eq_sup' ⟨i, mem_clusterOf c1D i⟩ (fun j => dist1DNat i j)
    rcases hmem with ⟨j, hj, hjeq⟩
    unfold loss1DNat
    rw [hjeq, ← dist1D_eq_cast]
    exact le_maxLoss dist1D i (mem_clusterOf c1D i) hj

/-- Every triple `{a, b, c}` of 3 distinct agents in `Fin 9` fails to strictly improve all 3
under `dist1D` relative to `c1D`. Checked purely inside the Lean kernel (`decide`). -/
lemma no_triple_deviates_1D :
    ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c →
      loss1DNat a ≤ max (dist1DNat a b) (dist1DNat a c) ∨
      loss1DNat b ≤ max (dist1DNat b a) (dist1DNat b c) ∨
      loss1DNat c ≤ max (dist1DNat c a) (dist1DNat c b) := by
  decide

/-- **Positive Control 1:** `c1D` lies in the exact `1`-core of the 1D `x`-projection of `ptsR2`. -/
theorem pos_control_1d_x_proj : InCore dist1D c1D := by
  intro ⟨S, hcard, hstrict⟩
  have hcard3 : 3 ≤ S.card := by
    norm_num at hcard
    exact hcard
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard3
  rw [Finset.card_eq_three] at hTcard
  rcases hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have haS : a ∈ S := hTS (by simp)
  have hbS : b ∈ S := hTS (by simp)
  have hcS : c ∈ S := hTS (by simp)
  have ha := hstrict a haS
  have hb := hstrict b hbS
  have hc := hstrict c hcS
  rw [one_mul, maxLoss_c1D_eq] at ha hb hc
  have h_le : ∀ (x y : Fin 9) (hx : x ∈ S), y ∈ S →
      (dist1DNat x y : ℝ) ≤ maxLoss dist1D x S hx := by
    intro x y hx hy
    rw [← dist1D_eq_cast]
    exact le_maxLoss dist1D x hx hy
  have ha1 : (dist1DNat a b : ℝ) < (loss1DNat a : ℝ) := lt_of_le_of_lt (h_le a b haS hbS) ha
  have ha2 : (dist1DNat a c : ℝ) < (loss1DNat a : ℝ) := lt_of_le_of_lt (h_le a c haS hcS) ha
  have hb1 : (dist1DNat b a : ℝ) < (loss1DNat b : ℝ) := lt_of_le_of_lt (h_le b a hbS haS) hb
  have hb2 : (dist1DNat b c : ℝ) < (loss1DNat b : ℝ) := lt_of_le_of_lt (h_le b c hbS hcS) hb
  have hc1 : (dist1DNat c a : ℝ) < (loss1DNat c : ℝ) := lt_of_le_of_lt (h_le c a hcS haS) hc
  have hc2 : (dist1DNat c b : ℝ) < (loss1DNat c : ℝ) := lt_of_le_of_lt (h_le c b hcS hbS) hc
  have hna : max (dist1DNat a b) (dist1DNat a c) < loss1DNat a :=
    max_lt (by exact_mod_cast ha1) (by exact_mod_cast ha2)
  have hnb : max (dist1DNat b a) (dist1DNat b c) < loss1DNat b :=
    max_lt (by exact_mod_cast hb1) (by exact_mod_cast hb2)
  have hnc : max (dist1DNat c a) (dist1DNat c b) < loss1DNat c :=
    max_lt (by exact_mod_cast hc1) (by exact_mod_cast hc2)
  rcases no_triple_deviates_1D a b c hab hac hbc with h | h | h <;> omega

/-! ### Positive Control 2: First 8 points `ptsR2 0 .. ptsR2 7` in `ℝ²` -/

/-- Distance metric restricted to the first 8 points of `ptsR2` in `ℝ²`. -/
noncomputable def distR2_8 (i j : Fin 8) : ℝ := distR2 i.castSucc j.castSucc

def sqDistNat8 (i j : Fin 8) : ℕ := sqDistNat i.castSucc j.castSucc

/-- Explicit `3`-clustering of the first 8 points: `{0,1,4,7}, {2,3,5}, {6}`. -/
def cR2_8 : Fin 8 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 0

def lossSq8Nat (i : Fin 8) : ℕ :=
  (clusterOf cR2_8 i).sup' ⟨i, mem_clusterOf cR2_8 i⟩ (fun j => sqDistNat8 i j)

lemma maxLoss_cR2_8_eq (i : Fin 8) :
    maxLoss distR2_8 i (clusterOf cR2_8 i) (mem_clusterOf cR2_8 i) = Real.sqrt (lossSq8Nat i : ℝ) := by
  apply le_antisymm
  · rw [maxLoss_le_iff]
    intro j hj
    unfold distR2_8
    rw [distR2_eq_sqrt_sqDistNat]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Finset.le_sup' (f := fun j => sqDistNat8 i j) hj
  · have hmem := Finset.exists_mem_eq_sup' ⟨i, mem_clusterOf cR2_8 i⟩ (fun j => sqDistNat8 i j)
    rcases hmem with ⟨j, hj, hjeq⟩
    unfold lossSq8Nat
    rw [hjeq]
    have hdj : Real.sqrt (sqDistNat8 i j : ℝ) = distR2_8 i j := by
      unfold distR2_8 sqDistNat8
      rw [distR2_eq_sqrt_sqDistNat]
    rw [hdj]
    exact le_maxLoss distR2_8 i (mem_clusterOf cR2_8 i) hj

lemma no_triple_deviates_8 :
    ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      lossSq8Nat a ≤ max (sqDistNat8 a b) (sqDistNat8 a c) ∨
      lossSq8Nat b ≤ max (sqDistNat8 b a) (sqDistNat8 b c) ∨
      lossSq8Nat c ≤ max (sqDistNat8 c a) (sqDistNat8 c b) := by
  decide

/-- **Positive Control 2:** Removing just `p₈` from our 9-point `ℝ²` counterexample yields an
8-point `ℝ²` instance with an explicit `1`-core `3`-clustering `cR2_8`. -/
theorem pos_control_first8_r2 : InCore distR2_8 cR2_8 := by
  intro ⟨S, hcard, hstrict⟩
  have hcard3 : 3 ≤ S.card := by
    have hgt2 : (2 : ℝ) < (S.card : ℝ) := by
      have : (8 : ℝ) / 3 > 2 := by norm_num
      linarith
    have hgt2N : 2 < S.card := by exact_mod_cast hgt2
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard3
  rw [Finset.card_eq_three] at hTcard
  rcases hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have haS : a ∈ S := hTS (by simp)
  have hbS : b ∈ S := hTS (by simp)
  have hcS : c ∈ S := hTS (by simp)
  have ha := hstrict a haS
  have hb := hstrict b hbS
  have hc := hstrict c hcS
  rw [one_mul, maxLoss_cR2_8_eq] at ha hb hc
  have hsq_lt : ∀ (x y : Fin 8) (hx : x ∈ S), y ∈ S →
      maxLoss distR2_8 x S hx < Real.sqrt (lossSq8Nat x : ℝ) →
      sqDistNat8 x y < lossSq8Nat x := by
    intro x y hx hy hlt
    have hle : distR2_8 x y ≤ maxLoss distR2_8 x S hx := le_maxLoss distR2_8 x hx hy
    have h1 : Real.sqrt (sqDistNat8 x y : ℝ) < Real.sqrt (lossSq8Nat x : ℝ) := by
      have hdx : Real.sqrt (sqDistNat8 x y : ℝ) = distR2_8 x y := by
        unfold distR2_8 sqDistNat8; rw [distR2_eq_sqrt_sqDistNat]
      rw [hdx]
      exact lt_of_le_of_lt hle hlt
    have h2 : (sqDistNat8 x y : ℝ) < (lossSq8Nat x : ℝ) := by
      by_contra hge
      push Not at hge
      exact not_le_of_gt h1 (Real.sqrt_le_sqrt hge)
    exact_mod_cast h2
  have hna : max (sqDistNat8 a b) (sqDistNat8 a c) < lossSq8Nat a :=
    max_lt (hsq_lt a b haS hbS ha) (hsq_lt a c haS hcS ha)
  have hnb : max (sqDistNat8 b a) (sqDistNat8 b c) < lossSq8Nat b :=
    max_lt (hsq_lt b a hbS haS hb) (hsq_lt b c hbS hcS hb)
  have hnc : max (sqDistNat8 c a) (sqDistNat8 c b) < lossSq8Nat c :=
    max_lt (hsq_lt c a hcS haS hc) (hsq_lt c b hcS hbS hc)
  rcases no_triple_deviates_8 a b c hab hac hbc with h | h | h <;> omega

end MaxLossCore
