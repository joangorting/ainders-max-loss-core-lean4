/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MaxLossCore.WitnessR2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pruned Decision-Tree Certificate for Empty α-Core in ℝ² (n = 9, k = 3)

Proves unconditionally inside the Lean kernel (`0 sorry`, `0 native_decide`, `0 Float`,
standard axioms only) that for ALL `3^9 = 19,683` labeled `3`-clusterings `c : Fin 9 → Fin 3`
(and all explicit `KPartition 9 3` partitions), the 9-point `ℝ²` Euclidean instance `ptsR2`
has NO `α`-core clustering for any `α ∈ [0, √(324850 / 246773))` (`√(324850 / 246773) ≈ 1.147341`).
-/

@[expose] public section

namespace MaxLossCore

/-- Pruned decision-tree certificate covering all `3`-clusterings of `Fin 9` (up to label symmetry).
- `leaf i0 i1 i2 m0 m1 m2`: deviating triad `{i0, i1, i2}` with cluster mates `m0, m1, m2`.
- `branch2 v t0 t1`: splits on `c v = 0` vs `c v ≠ 0` (valid when all prior bindings have label `0`).
- `branch3 v t0 t1 t2`: splits on `c v ∈ {0, 1, 2}`. -/
inductive CertTree where
  | leaf (i0 i1 i2 m0 m1 m2 : Fin 9) : CertTree
  | branch2 (v : Fin 9) (t0 t1 : CertTree) : CertTree
  | branch3 (v : Fin 9) (t0 t1 t2 : CertTree) : CertTree

/-- Look up the assigned cluster of agent `u` in an environment `env`. -/
def lookupEnv : List (Fin 9 × Fin 3) → Fin 9 → Option (Fin 3)
  | [], _ => none
  | (u, lbl) :: rest, x => if x = u then some lbl else lookupEnv rest x

/-- Check whether `u` and `v` are both bound in `env` to the exact same cluster label. -/
def sameAssigned (env : List (Fin 9 × Fin 3)) (u v : Fin 9) : Bool :=
  match lookupEnv env u, lookupEnv env v with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- Check whether a single leaf `(i0, i1, i2, m0, m1, m2)` certifies an `α`-core deviation
for every `c` extending `env` and every `α ∈ [0, √(alphaSqNum / alphaSqDen))`. -/
def checkLeaf (env : List (Fin 9 × Fin 3)) (i0 i1 i2 m0 m1 m2 : Fin 9) : Bool :=
  decide (i0 ≠ i1) && decide (i0 ≠ i2) && decide (i1 ≠ i2) &&
  decide (i0 ≠ m0) && decide (i1 ≠ m1) && decide (i2 ≠ m2) &&
  sameAssigned env i0 m0 && sameAssigned env i1 m1 && sameAssigned env i2 m2 &&
  decide (alphaSqNum * sqDistNat i0 i1 ≤ alphaSqDen * sqDistNat i0 m0) &&
  decide (alphaSqNum * sqDistNat i0 i2 ≤ alphaSqDen * sqDistNat i0 m0) &&
  decide (alphaSqNum * sqDistNat i1 i0 ≤ alphaSqDen * sqDistNat i1 m1) &&
  decide (alphaSqNum * sqDistNat i1 i2 ≤ alphaSqDen * sqDistNat i1 m1) &&
  decide (alphaSqNum * sqDistNat i2 i0 ≤ alphaSqDen * sqDistNat i2 m2) &&
  decide (alphaSqNum * sqDistNat i2 i1 ≤ alphaSqDen * sqDistNat i2 m2)

/-- Recursive verifier of a `CertTree`. `onlyZero = true` enforces that every binding in `env`
has label `0`, justifying the `Equiv.swap 1 2` symmetry collapse in `branch2`. -/
def checkTree : CertTree → List (Fin 9 × Fin 3) → Bool → Bool
  | .leaf i0 i1 i2 m0 m1 m2, env, _ => checkLeaf env i0 i1 i2 m0 m1 m2
  | .branch2 v t0 t1, env, onlyZero =>
      onlyZero &&
      checkTree t0 ((v, 0) :: env) true &&
      checkTree t1 ((v, 1) :: env) false
  | .branch3 v t0 t1 t2, env, _ =>
      checkTree t0 ((v, 0) :: env) false &&
      checkTree t1 ((v, 1) :: env) false &&
      checkTree t2 ((v, 2) :: env) false

/-- Environment consistency predicate: every binding `(u, lbl)` in `env` matches `c u = lbl`. -/
def EnvMatches (c : Fin 9 → Fin 3) (env : List (Fin 9 × Fin 3)) : Prop :=
  ∀ p ∈ env, c p.1 = p.2

/-- All bindings in `env` have label `0`. -/
def EnvOnlyZero (env : List (Fin 9 × Fin 3)) : Prop :=
  ∀ p ∈ env, p.2 = 0

lemma lookupEnv_sound {c : Fin 9 → Fin 3} {env : List (Fin 9 × Fin 3)}
    (h : EnvMatches c env) {u : Fin 9} {lbl : Fin 3}
    (hl : lookupEnv env u = some lbl) : c u = lbl := by
  induction env with
  | nil => simp [lookupEnv] at hl
  | cons p rest ih =>
    simp only [lookupEnv] at hl
    split_ifs at hl with heq
    · have hlbl : p.2 = lbl := Option.some.inj hl
      have hp : c p.1 = p.2 := h p (by simp)
      rw [heq, hp, hlbl]
    · exact ih (fun q hq => h q (by simp [hq])) hl

lemma sameAssigned_sound {c : Fin 9 → Fin 3} {env : List (Fin 9 × Fin 3)}
    (h : EnvMatches c env) {u v : Fin 9} (hs : sameAssigned env u v = true) :
    c u = c v := by
  unfold sameAssigned at hs
  cases hu : lookupEnv env u with
  | none => simp [hu] at hs
  | some a =>
    cases hv : lookupEnv env v with
    | none => simp [hu, hv] at hs
    | some b =>
      simp only [hu, hv, decide_eq_true_eq] at hs
      rw [lookupEnv_sound h hu, lookupEnv_sound h hv, hs]

lemma checkLeaf_sound {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ))
    {c : Fin 9 → Fin 3} {env : List (Fin 9 × Fin 3)}
    (henv : EnvMatches c env)
    {i0 i1 i2 m0 m1 m2 : Fin 9}
    (hchk : checkLeaf env i0 i1 i2 m0 m1 m2 = true) :
    ¬ InAlphaCore distR2 α c := by
  unfold checkLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, hm0⟩, hm1⟩, hm2⟩, hs0⟩, hs1⟩, hs2⟩,
      hq01⟩, hq02⟩, hq10⟩, hq12⟩, hq20⟩, hq21⟩
  have hcm0 : c m0 = c i0 := (sameAssigned_sound henv hs0).symm
  have hcm1 : c m1 = c i1 := (sameAssigned_sound henv hs1).symm
  have hcm2 : c m2 = c i2 := (sameAssigned_sound henv hs2).symm
  intro hcore
  apply hcore
  let S : Finset (Fin 9) := {i0, i1, i2}
  refine ⟨S, ?_, ?_⟩
  · have hcard : S.card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    rw [hcard]
    norm_num
  · intro i hi
    have hmem : i = i0 ∨ i = i1 ∨ i = i2 := by
      simpa [S] using hi
    have h_of_mate : ∀ (x m : Fin 9) (hx : x ∈ S), c m = c x →
        (∀ y ∈ S, α * distR2 x y < distR2 x m) →
        α * maxLoss distR2 x S hx < maxLoss distR2 x (clusterOf c x) (mem_clusterOf c x) := by
      intro x m hx hcm hall
      have hmax_lt : α * maxLoss distR2 x S hx < distR2 x m := by
        by_cases hαz : α = 0
        · rw [hαz, zero_mul]
          have h00 := hall x hx
          rw [hαz, zero_mul] at h00
          exact h00
        · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
          rw [← lt_div_iff₀' hαpos, maxLoss_lt_iff]
          intro y hy
          rw [lt_div_iff₀' hαpos]
          exact hall y hy
      have hm_le : distR2 x m ≤ maxLoss distR2 x (clusterOf c x) (mem_clusterOf c x) :=
        le_maxLoss distR2 x (mem_clusterOf c x) ((mem_clusterOf_iff c x m).mpr hcm)
      exact lt_of_lt_of_le hmax_lt hm_le
    rcases hmem with rfl | rfl | rfl
    · apply h_of_mate i m0 hi hcm0
      intro y hy
      have hy' : y = i ∨ y = i1 ∨ y = i2 := by simpa [S] using hy
      rcases hy' with rfl | rfl | rfl
      · rw [distR2_isStrictMetric.diag_zero, mul_zero]
        exact distR2_isStrictMetric.pos_of_ne y m0 hm0
      · exact alpha_mul_distR2_lt hα0 hα hm0 hq01
      · exact alpha_mul_distR2_lt hα0 hα hm0 hq02
    · apply h_of_mate i m1 hi hcm1
      intro y hy
      have hy' : y = i0 ∨ y = i ∨ y = i2 := by simpa [S] using hy
      rcases hy' with rfl | rfl | rfl
      · exact alpha_mul_distR2_lt hα0 hα hm1 hq10
      · rw [distR2_isStrictMetric.diag_zero, mul_zero]
        exact distR2_isStrictMetric.pos_of_ne y m1 hm1
      · exact alpha_mul_distR2_lt hα0 hα hm1 hq12
    · apply h_of_mate i m2 hi hcm2
      intro y hy
      have hy' : y = i0 ∨ y = i1 ∨ y = i := by simpa [S] using hy
      rcases hy' with rfl | rfl | rfl
      · exact alpha_mul_distR2_lt hα0 hα hm2 hq20
      · exact alpha_mul_distR2_lt hα0 hα hm2 hq21
      · rw [distR2_isStrictMetric.diag_zero, mul_zero]
        exact distR2_isStrictMetric.pos_of_ne y m2 hm2

/-- Soundness of the recursive decision-tree certificate checker. -/
theorem checkTree_sound {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ))
    (t : CertTree) :
    ∀ (env : List (Fin 9 × Fin 3)) (onlyZero : Bool) (c : Fin 9 → Fin 3),
      checkTree t env onlyZero = true →
      EnvMatches c env →
      (onlyZero = true → EnvOnlyZero env) →
      ¬ InAlphaCore distR2 α c := by
  induction t with
  | leaf i0 i1 i2 m0 m1 m2 =>
    intro env _ c hchk henv _
    exact checkLeaf_sound hα0 hα henv hchk
  | branch2 v t0 t1 ih0 ih1 =>
    intro env onlyZero c hchk henv hzero
    simp only [checkTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hoz, h0⟩, h1⟩
    have hAllZero : EnvOnlyZero env := hzero hoz
    have hcv_cases : c v = 0 ∨ c v = 1 ∨ c v = 2 := by
      have hv := (c v).isLt
      omega
    rcases hcv_cases with hcv | hcv | hcv
    · exact ih0 ((v, 0) :: env) true c h0
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hcv
          · exact henv p hp)
        (fun _ p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · rfl
          · exact hAllZero p hp)
    · exact ih1 ((v, 1) :: env) false c h1
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hcv
          · exact henv p hp)
        (fun h => Bool.noConfusion h)
    · let σ : Fin 3 ≃ Fin 3 := Equiv.swap (1 : Fin 3) (2 : Fin 3)
      rw [← inAlphaCore_comp_equiv distR2 α σ c]
      exact ih1 ((v, 1) :: env) false (σ ∘ c) h1
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp [Function.comp, hcv, σ]
          · have hp0 : p.2 = 0 := hAllZero p hp
            have hcp : c p.1 = 0 := by rw [henv p hp, hp0]
            simp only [Function.comp, hcp, hp0, σ]
            decide)
        (fun h => Bool.noConfusion h)
  | branch3 v t0 t1 t2 ih0 ih1 ih2 =>
    intro env _ c hchk henv _
    simp only [checkTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨h0, h1⟩, h2⟩
    have hcv_cases : c v = 0 ∨ c v = 1 ∨ c v = 2 := by
      have hv := (c v).isLt
      omega
    rcases hcv_cases with hcv | hcv | hcv
    · exact ih0 ((v, 0) :: env) false c h0
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hcv
          · exact henv p hp)
        (fun h => Bool.noConfusion h)
    · exact ih1 ((v, 1) :: env) false c h1
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hcv
          · exact henv p hp)
        (fun h => Bool.noConfusion h)
    · exact ih2 ((v, 2) :: env) false c h2
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hcv
          · exact henv p hp)
        (fun h => Bool.noConfusion h)

/-- The 346-leaf pruned decision-tree certificate for `ptsR2` (`n = 9`, `k = 3`). -/
def r2CertTree : CertTree :=
  (.branch2 3
    (.branch2 7
      (.branch2 1
        (.leaf 0 1 7 3 3 3)
        (.branch3 6
          (.branch3 5
            (.leaf 0 5 6 3 3 3)
            (.leaf 0 1 7 3 5 3)
            (.branch3 2
              (.leaf 0 2 6 3 3 3)
              (.leaf 0 1 7 3 2 3)
              (.leaf 0 2 7 3 5 3)))
          (.leaf 0 1 7 3 6 3)
          (.branch3 5
            (.branch3 2
              (.leaf 0 2 5 3 3 3)
              (.leaf 0 1 7 3 2 3)
              (.leaf 0 2 7 3 6 3))
            (.leaf 0 1 7 3 5 3)
            (.branch3 4
              (.leaf 0 4 7 3 3 3)
              (.branch3 2
                (.leaf 0 2 7 3 3 3)
                (.leaf 0 1 4 3 2 2)
                (.leaf 0 2 7 3 5 3))
              (.leaf 0 4 7 3 5 3)))))
      (.branch3 5
        (.branch3 6
          (.leaf 0 5 6 3 3 3)
          (.leaf 0 5 6 3 3 7)
          (.branch3 4
            (.branch3 8
              (.leaf 0 4 8 3 3 3)
              (.leaf 0 4 7 3 3 8)
              (.leaf 0 4 8 3 3 6))
            (.branch3 1
              (.leaf 0 1 4 3 3 7)
              (.branch3 8
                (.leaf 0 4 8 3 7 3)
                (.leaf 0 1 4 3 8 7)
                (.leaf 0 4 8 3 7 6))
              (.leaf 0 1 4 3 6 7))
            (.leaf 0 5 6 3 3 4)))
        (.branch3 6
          (.leaf 0 5 6 3 7 3)
          (.leaf 0 5 6 3 7 7)
          (.branch3 1
            (.leaf 0 1 7 3 3 5)
            (.leaf 0 1 7 3 5 5)
            (.leaf 0 1 7 3 6 5)))
        (.branch3 4
          (.branch3 6
            (.branch3 8
              (.leaf 0 4 8 3 3 3)
              (.leaf 0 4 7 3 3 8)
              (.leaf 0 4 8 3 3 5))
            (.leaf 0 4 7 3 3 6)
            (.branch3 1
              (.leaf 0 1 4 3 3 3)
              (.branch3 8
                (.leaf 0 4 8 3 3 3)
                (.leaf 0 1 4 3 8 3)
                (.leaf 0 4 8 3 3 5))
              (.leaf 0 1 4 3 5 3)))
          (.branch3 6
            (.branch3 1
              (.leaf 0 1 4 3 3 7)
              (.branch3 8
                (.leaf 0 4 8 3 7 3)
                (.leaf 0 1 4 3 8 7)
                (.leaf 0 4 8 3 7 5))
              (.leaf 0 1 4 3 5 7))
            (.leaf 0 4 7 3 6 6)
            (.branch3 1
              (.leaf 0 1 4 3 3 7)
              (.branch3 8
                (.leaf 0 4 8 3 7 3)
                (.leaf 0 1 4 3 8 7)
                (.leaf 0 4 8 3 7 5))
              (.leaf 0 1 4 3 5 7)))
          (.branch3 6
            (.leaf 0 5 6 3 4 3)
            (.leaf 0 4 7 3 5 6)
            (.leaf 0 5 6 3 4 4)))))
    (.branch3 7
      (.branch3 5
        (.branch3 4
          (.leaf 0 4 7 5 5 5)
          (.leaf 0 4 7 5 3 5)
          (.branch3 6
            (.branch3 2
              (.leaf 0 2 7 5 5 5)
              (.leaf 0 2 7 5 3 5)
              (.leaf 0 2 7 5 4 5))
            (.branch3 2
              (.leaf 0 2 7 5 5 5)
              (.leaf 0 2 7 5 3 5)
              (.leaf 0 2 7 5 4 5))
            (.leaf 0 4 7 5 6 5)))
        (.branch3 6
          (.branch3 1
            (.leaf 0 1 7 6 6 6)
            (.leaf 0 1 7 6 3 6)
            (.branch3 2
              (.leaf 0 2 7 6 6 6)
              (.leaf 0 2 7 6 3 6)
              (.leaf 0 1 7 6 2 6)))
          (.branch3 8
            (.branch3 1
              (.leaf 5 6 8 3 3 1)
              (.leaf 3 5 6 1 1 1)
              (.branch3 2
                (.leaf 0 2 7 8 8 8)
                (.leaf 0 2 7 8 3 8)
                (.leaf 0 2 7 8 1 8)))
            (.leaf 5 6 8 3 3 3)
            (.branch3 1
              (.branch3 2
                (.leaf 2 5 6 1 3 3)
                (.leaf 2 5 6 3 3 3)
                (.leaf 2 5 6 8 3 3))
              (.leaf 3 5 6 1 1 1)
              (.leaf 5 6 8 3 3 1)))
          (.branch3 1
            (.branch3 8
              (.branch3 4
                (.leaf 0 4 8 1 7 1)
                (.leaf 0 4 7 1 3 8)
                (.leaf 0 4 7 1 6 8))
              (.branch3 4
                (.leaf 0 4 8 1 7 3)
                (.leaf 0 4 8 1 3 3)
                (.leaf 0 4 8 1 6 3))
              (.branch3 4
                (.leaf 0 4 8 1 7 6)
                (.leaf 0 4 8 1 3 6)
                (.leaf 0 4 8 1 6 6)))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 2)
                (.leaf 2 3 5 1 1 1)
                (.branch3 8
                  (.leaf 0 2 7 8 6 8)
                  (.leaf 1 4 8 3 7 3)
                  (.leaf 2 5 6 8 1 8)))
              (.branch3 8
                (.leaf 0 4 7 8 3 8)
                (.leaf 1 4 8 3 3 3)
                (.branch3 2
                  (.leaf 1 4 7 3 3 2)
                  (.leaf 2 3 5 1 1 1)
                  (.leaf 2 5 6 8 1 8)))
              (.branch3 2
                (.leaf 1 4 7 3 6 2)
                (.leaf 2 3 5 1 1 1)
                (.leaf 2 5 6 4 1 4)))
            (.branch3 2
              (.branch3 4
                (.leaf 1 4 7 6 2 2)
                (.leaf 1 4 7 6 3 2)
                (.leaf 1 4 7 6 6 2))
              (.leaf 2 5 6 3 3 1)
              (.leaf 2 5 6 1 3 1))))
        (.branch3 6
          (.branch3 1
            (.leaf 0 1 7 6 6 6)
            (.leaf 0 1 7 6 3 6)
            (.leaf 0 1 7 6 5 6))
          (.branch3 1
            (.branch3 8
              (.branch3 4
                (.leaf 0 4 8 1 7 1)
                (.leaf 0 4 7 1 3 8)
                (.leaf 0 4 7 1 5 8))
              (.branch3 4
                (.leaf 0 4 8 1 7 3)
                (.leaf 0 4 8 1 3 3)
                (.leaf 0 4 8 1 5 3))
              (.branch3 4
                (.leaf 0 4 8 1 7 5)
                (.leaf 0 4 8 1 3 5)
                (.leaf 0 4 8 1 5 5)))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 2)
                (.leaf 2 3 6 1 1 1)
                (.branch3 8
                  (.leaf 0 2 7 8 5 8)
                  (.leaf 1 4 8 3 7 3)
                  (.leaf 2 5 6 8 8 1)))
              (.branch3 8
                (.leaf 0 4 7 8 3 8)
                (.leaf 1 4 8 3 3 3)
                (.branch3 2
                  (.leaf 1 4 7 3 3 2)
                  (.leaf 2 3 6 1 1 1)
                  (.leaf 2 5 6 8 8 1)))
              (.branch3 2
                (.leaf 1 4 7 3 5 2)
                (.leaf 2 3 6 1 1 1)
                (.leaf 2 5 6 4 4 1)))
            (.branch3 2
              (.branch3 4
                (.leaf 1 4 7 5 2 2)
                (.leaf 1 4 7 5 3 2)
                (.leaf 1 4 7 5 5 2))
              (.leaf 2 5 6 3 1 3)
              (.leaf 2 5 6 1 1 3)))
          (.branch3 1
            (.branch3 8
              (.branch3 4
                (.leaf 0 4 8 1 7 1)
                (.leaf 0 4 7 1 3 8)
                (.leaf 0 4 7 1 5 8))
              (.branch3 4
                (.leaf 0 4 8 1 7 3)
                (.leaf 0 4 8 1 3 3)
                (.leaf 0 4 8 1 5 3))
              (.branch3 4
                (.leaf 0 4 8 1 7 5)
                (.leaf 0 4 8 1 3 5)
                (.leaf 0 4 8 1 5 5)))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 2)
                (.branch3 8
                  (.leaf 0 2 7 8 1 8)
                  (.leaf 1 4 8 2 7 3)
                  (.leaf 2 5 6 1 8 8))
                (.branch3 8
                  (.leaf 0 2 7 8 5 8)
                  (.leaf 1 4 8 3 7 3)
                  (.leaf 2 5 6 8 8 8)))
              (.branch3 2
                (.leaf 1 4 7 3 3 2)
                (.branch3 8
                  (.leaf 0 2 4 8 1 3)
                  (.leaf 1 4 8 2 2 3)
                  (.leaf 2 5 6 1 8 8))
                (.branch3 8
                  (.leaf 0 2 7 8 5 8)
                  (.leaf 1 4 8 3 3 3)
                  (.leaf 2 5 6 8 8 8)))
              (.branch3 8
                (.leaf 0 4 7 8 5 8)
                (.leaf 1 4 8 3 5 3)
                (.branch3 2
                  (.leaf 1 4 7 3 5 2)
                  (.leaf 2 5 6 1 4 4)
                  (.leaf 2 5 6 4 4 4))))
            (.branch3 8
              (.branch3 4
                (.branch3 2
                  (.leaf 0 2 7 8 4 8)
                  (.leaf 0 2 7 8 3 8)
                  (.leaf 0 2 7 8 1 8))
                (.leaf 0 4 7 8 3 8)
                (.leaf 0 4 7 8 5 8))
              (.leaf 3 5 6 8 1 1)
              (.leaf 5 6 8 1 1 1)))))
      (.branch3 5
        (.branch3 4
          (.leaf 0 4 7 5 5 3)
          (.leaf 0 4 7 5 3 3)
          (.branch3 6
            (.branch3 2
              (.leaf 0 2 7 5 5 3)
              (.leaf 0 2 7 5 3 3)
              (.leaf 0 2 7 5 4 3))
            (.branch3 2
              (.leaf 0 2 7 5 5 3)
              (.leaf 0 2 7 5 3 3)
              (.leaf 0 2 7 5 4 3))
            (.leaf 0 4 7 5 6 3)))
        (.branch3 6
          (.branch3 1
            (.leaf 0 1 7 6 6 3)
            (.leaf 0 1 7 6 3 3)
            (.branch3 2
              (.leaf 0 2 7 6 6 3)
              (.leaf 0 2 7 6 3 3)
              (.leaf 0 1 7 6 2 3)))
          (.branch3 8
            (.branch3 2
              (.leaf 0 2 7 8 8 3)
              (.leaf 0 2 7 8 3 3)
              (.branch3 1
                (.leaf 5 6 8 3 3 1)
                (.leaf 3 5 6 1 1 1)
                (.leaf 0 2 7 8 1 3)))
            (.leaf 5 6 8 3 3 3)
            (.branch3 1
              (.branch3 2
                (.leaf 0 2 7 1 1 3)
                (.leaf 0 2 7 1 3 3)
                (.leaf 0 2 7 1 8 3))
              (.leaf 3 5 6 1 1 1)
              (.leaf 5 6 8 3 3 1)))
          (.branch3 1
            (.branch3 2
              (.leaf 0 2 7 1 1 3)
              (.leaf 0 2 7 1 3 3)
              (.leaf 0 2 7 1 6 3))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 3)
                (.leaf 2 3 5 1 1 1)
                (.branch3 8
                  (.leaf 0 2 7 8 6 3)
                  (.leaf 1 7 8 3 3 3)
                  (.leaf 2 5 6 8 1 8)))
              (.leaf 1 4 7 3 3 3)
              (.leaf 1 4 7 3 6 3))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 6 2 3)
                (.leaf 2 5 6 3 3 1)
                (.leaf 2 5 6 1 3 1))
              (.leaf 1 4 7 6 3 3)
              (.leaf 1 4 7 6 6 3))))
        (.branch3 6
          (.branch3 1
            (.leaf 0 1 7 6 6 3)
            (.leaf 0 1 7 6 3 3)
            (.leaf 0 1 7 6 5 3))
          (.branch3 1
            (.branch3 2
              (.leaf 0 2 7 1 1 3)
              (.leaf 0 2 7 1 3 3)
              (.leaf 0 2 7 1 5 3))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 3)
                (.leaf 2 3 6 1 1 1)
                (.branch3 8
                  (.leaf 0 2 7 8 5 3)
                  (.leaf 1 7 8 3 3 3)
                  (.leaf 2 5 6 8 8 1)))
              (.leaf 1 4 7 3 3 3)
              (.leaf 1 4 7 3 5 3))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 5 2 3)
                (.leaf 2 5 6 3 1 3)
                (.leaf 2 5 6 1 1 3))
              (.leaf 1 4 7 5 3 3)
              (.leaf 1 4 7 5 5 3)))
          (.branch3 1
            (.branch3 4
              (.branch3 2
                (.leaf 0 2 7 1 1 3)
                (.leaf 0 2 7 1 3 3)
                (.leaf 0 2 7 1 5 3))
              (.leaf 0 4 7 1 3 3)
              (.leaf 0 4 7 1 5 3))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 3)
                (.branch3 8
                  (.leaf 0 2 7 8 1 3)
                  (.leaf 1 7 8 2 3 3)
                  (.leaf 2 5 6 1 8 8))
                (.branch3 8
                  (.leaf 0 2 7 8 5 3)
                  (.leaf 1 7 8 3 3 3)
                  (.leaf 2 5 6 8 8 8)))
              (.leaf 1 4 7 3 3 3)
              (.leaf 1 4 7 3 5 3))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 5 2 3)
                (.leaf 2 5 6 3 1 1)
                (.leaf 2 5 6 1 1 1))
              (.leaf 1 4 7 5 3 3)
              (.leaf 1 4 7 5 5 3)))))
      (.branch3 5
        (.branch3 4
          (.branch3 6
            (.branch3 8
              (.leaf 0 4 8 5 5 5)
              (.leaf 0 4 8 5 5 3)
              (.leaf 0 4 7 5 5 8))
            (.branch3 2
              (.leaf 2 5 6 4 0 3)
              (.leaf 2 5 6 3 0 3)
              (.leaf 0 4 7 5 5 2))
            (.leaf 0 4 7 5 5 6))
          (.branch3 6
            (.branch3 8
              (.leaf 0 4 8 5 3 5)
              (.leaf 0 4 8 5 3 3)
              (.leaf 0 4 7 5 3 8))
            (.branch3 8
              (.leaf 0 4 8 5 3 5)
              (.leaf 0 4 8 5 3 3)
              (.leaf 0 4 7 5 3 8))
            (.leaf 0 4 7 5 3 6))
          (.branch3 6
            (.branch3 8
              (.leaf 0 4 8 5 7 5)
              (.leaf 0 4 8 5 7 3)
              (.leaf 0 4 8 5 7 7))
            (.branch3 1
              (.leaf 0 1 4 5 5 7)
              (.leaf 0 1 4 5 3 7)
              (.branch3 2
                (.branch3 8
                  (.leaf 0 4 8 5 7 2)
                  (.leaf 0 4 8 5 7 3)
                  (.leaf 0 1 4 5 8 7))
                (.leaf 2 5 6 3 0 3)
                (.leaf 0 1 4 5 2 2)))
            (.leaf 0 4 7 5 6 6)))
        (.branch3 6
          (.branch3 1
            (.branch3 8
              (.leaf 5 6 8 3 1 1)
              (.leaf 0 1 8 6 6 3)
              (.leaf 0 1 7 6 6 8))
            (.branch3 4
              (.leaf 0 1 4 6 3 6)
              (.leaf 0 1 4 6 3 3)
              (.leaf 0 1 4 6 3 7))
            (.branch3 2
              (.branch3 8
                (.leaf 2 5 6 8 3 0)
                (.branch3 4
                  (.leaf 0 4 8 6 2 3)
                  (.leaf 0 4 8 6 3 3)
                  (.leaf 0 4 8 6 7 3))
                (.leaf 0 1 7 6 8 8))
              (.leaf 2 5 6 3 3 0)
              (.leaf 0 1 7 6 2 2)))
          (.branch3 8
            (.branch3 1
              (.leaf 5 6 8 3 3 1)
              (.leaf 3 5 6 1 1 1)
              (.branch3 2
                (.leaf 2 5 6 8 3 3)
                (.leaf 2 5 6 3 3 3)
                (.leaf 2 5 6 1 3 3)))
            (.leaf 5 6 8 3 3 3)
            (.branch3 1
              (.branch3 2
                (.leaf 0 2 7 1 1 8)
                (.leaf 0 2 7 1 3 8)
                (.leaf 0 2 7 1 8 8))
              (.leaf 3 5 6 1 1 1)
              (.leaf 5 6 8 3 3 1)))
          (.branch3 1
            (.branch3 2
              (.leaf 0 2 7 1 1 6)
              (.leaf 0 2 7 1 3 6)
              (.leaf 0 2 7 1 6 6))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 6)
                (.leaf 2 3 5 1 1 1)
                (.branch3 8
                  (.leaf 0 2 7 8 6 6)
                  (.leaf 1 7 8 3 6 3)
                  (.leaf 2 5 6 8 1 7)))
              (.leaf 1 4 7 3 3 6)
              (.leaf 1 4 7 3 6 6))
            (.branch3 8
              (.branch3 2
                (.leaf 0 2 7 8 8 6)
                (.leaf 0 2 7 8 3 6)
                (.leaf 0 2 7 8 1 6))
              (.leaf 1 7 8 6 6 3)
              (.leaf 5 6 8 3 1 1))))
        (.branch3 6
          (.branch3 1
            (.leaf 0 1 7 6 6 5)
            (.leaf 0 1 7 6 3 5)
            (.leaf 0 1 7 6 5 5))
          (.branch3 1
            (.branch3 2
              (.leaf 0 2 7 1 1 5)
              (.leaf 0 2 7 1 3 5)
              (.leaf 0 2 7 1 5 5))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 5)
                (.leaf 2 3 6 1 1 1)
                (.branch3 8
                  (.leaf 0 2 7 8 5 5)
                  (.leaf 1 7 8 3 5 3)
                  (.leaf 2 5 6 8 7 1)))
              (.leaf 1 4 7 3 3 5)
              (.leaf 1 4 7 3 5 5))
            (.branch3 8
              (.branch3 2
                (.leaf 0 2 7 8 8 5)
                (.leaf 0 2 7 8 3 5)
                (.leaf 0 2 7 8 1 5))
              (.leaf 1 7 8 5 5 3)
              (.leaf 5 6 8 1 3 1)))
          (.branch3 1
            (.branch3 2
              (.leaf 0 2 7 1 1 5)
              (.leaf 0 2 7 1 3 5)
              (.leaf 0 2 7 1 5 5))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 3 2 5)
                (.leaf 2 5 6 1 7 7)
                (.branch3 8
                  (.leaf 0 2 7 8 5 5)
                  (.leaf 1 7 8 3 5 3)
                  (.leaf 2 5 6 8 7 7)))
              (.leaf 1 4 7 3 3 5)
              (.leaf 1 4 7 3 5 5))
            (.branch3 4
              (.branch3 2
                (.leaf 1 4 7 5 2 5)
                (.leaf 2 5 6 3 1 1)
                (.leaf 2 5 6 1 1 1))
              (.leaf 1 4 7 5 3 5)
              (.leaf 1 4 7 5 5 5)))))))

/-- Pure kernel verification (zero `native_decide`, pure definitional equality `rfl`). -/
theorem r2CertTree_valid : checkTree r2CertTree [(0, 0)] true = true := rfl

/-- **Main Theorem (Sharp α-Core Emptiness in ℝ², n = 9, k = 3):**
For the 9 pairwise-distinct integer lattice points `ptsR2` in `ℝ²` under standard Euclidean
distance, NO `3`-clustering lies in the `α`-core for any `α ∈ [0, √(324850 / 246773))`
(`√(324850 / 246773) ≈ 1.1473412691 > 1147 / 1000 > 8 / 7`). -/
theorem r2_n9_k3_empty_alpha_core {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ)) :
    ∀ c : Fin 9 → Fin 3, ¬ InAlphaCore distR2 α c := by
  intro c
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap (c 0) 0
  rw [← inAlphaCore_comp_equiv distR2 α σ c]
  exact checkTree_sound hα0 hα r2CertTree [(0, 0)] true (σ ∘ c) r2CertTree_valid
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      rw [hp]
      simp [Function.comp, σ])
    (fun _ p hp => by
      simp only [List.mem_singleton] at hp
      rw [hp])

/-- **Corollary 1 (Disproof of Open Question 1 of Caragiannis, Micha, Shah, NeurIPS 2024):**
There exists a strict 2D Euclidean instance (`n = 9`, `k = 3`) with NO clustering in the `1`-core
under maximum loss. -/
theorem r2_n9_k3_empty_core : ∀ c : Fin 9 → Fin 3, ¬ InCore distR2 c :=
  r2_n9_k3_empty_alpha_core (by norm_num) (by unfold alphaSqNum alphaSqDen; norm_num)

/-- **Corollary 2 (Concrete Rational Lower Bounds: `α = 1147 / 1000` and `α = 8 / 7`):** -/
theorem r2_n9_k3_empty_1147_core : ∀ c : Fin 9 → Fin 3, ¬ InAlphaCore distR2 (1147 / 1000) c :=
  r2_n9_k3_empty_alpha_core (by norm_num) (by unfold alphaSqNum alphaSqDen; norm_num)

theorem r2_n9_k3_empty_8_7_core : ∀ c : Fin 9 → Fin 3, ¬ InAlphaCore distR2 (8 / 7) c :=
  r2_n9_k3_empty_alpha_core (by norm_num) (by unfold alphaSqNum alphaSqDen; norm_num)

/-- **Corollary 3 (Weak-Plus-One-Strict α-Core Emptiness):** -/
theorem r2_n9_k3_empty_weak_alpha_core {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ)) :
    ∀ c : Fin 9 → Fin 3, ¬ InWeakAlphaCore distR2 α c :=
  fun c => not_inWeakAlphaCore_of_not_inAlphaCore (by norm_num) (by norm_num) distR2 α c
    (r2_n9_k3_empty_alpha_core hα0 hα c)

/-- **Corollary 4 (Explicit Set-Partition `KPartition 9 3` Formulation):** -/
theorem r2_n9_k3_empty_partition_alpha_core {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 < (alphaSqNum : ℝ) / (alphaSqDen : ℝ)) :
    ∀ P : KPartition 9 3, ¬ InAlphaCorePart distR2 α P :=
  fun P hP => r2_n9_k3_empty_alpha_core hα0 hα P.clusterIdx ((inAlphaCorePart_iff distR2 α P).mp hP)

end MaxLossCore
