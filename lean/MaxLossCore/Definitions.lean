/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core and α-Core Definitions for Maximum-Loss Non-Centroid Clustering

Formalization of Section 2 (Model) and Section 3 (Core, Definition 1) of
Ioannis Caragiannis, Evi Micha, and Nisarg Shah,
"Proportional Fairness in Non-Centroid Clustering", NeurIPS 2024 (arXiv:2410.23273v1),
with two natural extensions used in our analysis: (i) allowing arbitrary `α : ℝ` (extending
Definition 1's `α ≥ 1` domain to `α ≥ 0`; for non-negative losses, emptiness on `[0, α*)` is
logically equivalent to emptiness on `[1, α*)`, and omitting `1 ≤ α` simplifies theorem statements),
and (ii) formalizing weak-plus-one-strict blocking (`InWeakAlphaCore`) alongside strict-all blocking.
-/

@[expose] public section

namespace MaxLossCore

/-- A distance metric on `Fin n` (Caragiannis, Micha, Shah 2024, Section 2):
non-negative, zero diagonal, symmetric, and satisfying the triangle inequality. -/
structure IsMetric {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ d i j
  diag_zero : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j l, d i l ≤ d i j + d j l

/-- A strict distance metric on `Fin n` (also strictly positive off the diagonal). -/
structure IsStrictMetric {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop extends IsMetric d where
  pos_of_ne : ∀ i j, i ≠ j → 0 < d i j

/-- Standard 2-dimensional Euclidean distance `‖p - q‖₂` on `ℝ × ℝ`. -/
noncomputable def euclidDist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Standard 1-dimensional Euclidean distance `|x - y|` on `ℝ`. -/
noncomputable def euclidDist1 (x y : ℝ) : ℝ := |x - y|

lemma euclidDist2_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDist2 p q :=
  Real.sqrt_nonneg _

lemma euclidDist2_self (p : ℝ × ℝ) : euclidDist2 p p = 0 := by
  simp [euclidDist2]

lemma euclidDist2_symm (p q : ℝ × ℝ) : euclidDist2 p q = euclidDist2 q p := by
  unfold euclidDist2
  congr 1
  ring

lemma euclidDist2_triangle (p q r : ℝ × ℝ) :
    euclidDist2 p r ≤ euclidDist2 p q + euclidDist2 q r := by
  unfold euclidDist2
  set a := p.1 - q.1
  set b := p.2 - q.2
  set c := q.1 - r.1
  set d := q.2 - r.2
  have h1 : p.1 - r.1 = a + c := by simp [a, c]
  have h2 : p.2 - r.2 = b + d := by simp [b, d]
  rw [h1, h2]
  have hsq1 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hsq2 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hrhs : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hcs : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    have : 0 ≤ (a * d - b * c) ^ 2 := sq_nonneg _
    nlinarith
  have hprod : a * c + b * d ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
    calc a * c + b * d ≤ |a * c + b * d| := le_abs_self _
      _ = Real.sqrt ((a * c + b * d) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := Real.sqrt_le_sqrt hcs
  have hmul : Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) :=
    Real.sqrt_mul hsq1 _
  rw [hmul] at hprod
  have hsq_rhs : (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 =
      (a ^ 2 + b ^ 2) + 2 * (Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2)) +
      (c ^ 2 + d ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt hsq1, Real.sq_sqrt hsq2]
    ring
  rw [hsq_rhs]
  nlinarith

/-- Any point configuration in `ℝ²` induces a metric under `euclidDist2`. -/
theorem euclidDist2_isMetric {n : ℕ} (pts : Fin n → ℝ × ℝ) :
    IsMetric (fun i j => euclidDist2 (pts i) (pts j)) where
  nonneg _ _ := euclidDist2_nonneg _ _
  diag_zero _ := euclidDist2_self _
  symm _ _ := euclidDist2_symm _ _
  triangle _ _ _ := euclidDist2_triangle _ _ _

/-- Any pairwise-distinct point configuration in `ℝ²` induces a strict metric under `euclidDist2`. -/
theorem euclidDist2_isStrictMetric {n : ℕ} (pts : Fin n → ℝ × ℝ) (hinj : Function.Injective pts) :
    IsStrictMetric (fun i j => euclidDist2 (pts i) (pts j)) where
  toIsMetric := euclidDist2_isMetric pts
  pos_of_ne i j hne := by
    unfold euclidDist2
    apply Real.sqrt_pos.mpr
    have hpt : pts i ≠ pts j := fun h => hne (hinj h)
    by_contra hle
    push Not at hle
    have h1 : (pts i).1 - (pts j).1 = 0 := by
      nlinarith [sq_nonneg ((pts i).1 - (pts j).1), sq_nonneg ((pts i).2 - (pts j).2)]
    have h2 : (pts i).2 - (pts j).2 = 0 := by
      nlinarith [sq_nonneg ((pts i).1 - (pts j).1), sq_nonneg ((pts i).2 - (pts j).2)]
    apply hpt
    ext
    · linarith
    · linarith

/-- Any 1D point configuration in `ℝ` induces a metric under `euclidDist1`. -/
theorem euclidDist1_isMetric {n : ℕ} (pts : Fin n → ℝ) :
    IsMetric (fun i j => euclidDist1 (pts i) (pts j)) where
  nonneg _ _ := abs_nonneg _
  diag_zero _ := by simp [euclidDist1]
  symm _ _ := abs_sub_comm _ _
  triangle i j l := abs_sub_le (pts i) (pts j) (pts l)

/-- The cluster `C(i)` containing agent `i` under `k`-clustering `c : Fin n → Fin k`.
Empty clusters are permitted, matching Caragiannis, Micha, Shah (2024), Section 2. -/
def clusterOf {n k : ℕ} (c : Fin n → Fin k) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => c j = c i)

lemma mem_clusterOf {n k : ℕ} (c : Fin n → Fin k) (i : Fin n) : i ∈ clusterOf c i := by
  simp [clusterOf]

lemma mem_clusterOf_iff {n k : ℕ} (c : Fin n → Fin k) (i j : Fin n) :
    j ∈ clusterOf c i ↔ c j = c i := by
  simp [clusterOf]

lemma clusterOf_comp_equiv {n k : ℕ} (σ : Fin k ≃ Fin k) (c : Fin n → Fin k) (i : Fin n) :
    clusterOf (σ ∘ c) i = clusterOf c i := by
  ext j
  simp [clusterOf]

/-- Maximum loss of agent `i ∈ S` under distance `d`: `ℓ_i(S) = max_{j ∈ S} d(i, j)`. -/
noncomputable def maxLoss {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n)
    (S : Finset (Fin n)) (hi : i ∈ S) : ℝ :=
  S.sup' ⟨i, hi⟩ (fun j => d i j)

lemma le_maxLoss {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n)
    {S : Finset (Fin n)} (hi : i ∈ S) {j : Fin n} (hj : j ∈ S) :
    d i j ≤ maxLoss d i S hi :=
  Finset.le_sup' (f := fun j => d i j) hj

lemma maxLoss_lt_iff {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n)
    {S : Finset (Fin n)} (hi : i ∈ S) {t : ℝ} :
    maxLoss d i S hi < t ↔ ∀ j ∈ S, d i j < t :=
  Finset.sup'_lt_iff (H := ⟨i, hi⟩)

lemma maxLoss_le_iff {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n)
    {S : Finset (Fin n)} (hi : i ∈ S) {t : ℝ} :
    maxLoss d i S hi ≤ t ↔ ∀ j ∈ S, d i j ≤ t :=
  Finset.sup'_le_iff (H := ⟨i, hi⟩) (f := fun j => d i j)

/-- Strict-all `α`-core predicate (adapting Caragiannis, Micha, Shah 2024, Definition 1, which
restricts to `α ≥ 1`, naturally extended here to all `α : ℝ`): a `k`-clustering `c` lies in the
`α`-core iff no coalition `S ⊆ N` with `|S| ≥ n / k` satisfies `α · ℓ_i(S) < ℓ_i(C(i))` for all
`i ∈ S`. -/
def InAlphaCore {n k : ℕ} (d : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → Fin k) : Prop :=
  ¬ ∃ S : Finset (Fin n),
    (n : ℝ) / (k : ℝ) ≤ (S.card : ℝ) ∧
    ∀ i (hi : i ∈ S),
      α * maxLoss d i S hi < maxLoss d i (clusterOf c i) (mem_clusterOf c i)

/-- The exact `1`-core (simply called the core in Caragiannis, Micha, Shah 2024). -/
def InCore {n k : ℕ} (d : Fin n → Fin n → ℝ) (c : Fin n → Fin k) : Prop :=
  InAlphaCore d 1 c

/-- Weak-plus-one-strict `α`-core (stricter stability requirement: a coalition blocks if all
members weakly improve by factor `α` and at least one strictly improves). -/
def InWeakAlphaCore {n k : ℕ} (d : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → Fin k) : Prop :=
  ¬ ∃ S : Finset (Fin n),
    (n : ℝ) / (k : ℝ) ≤ (S.card : ℝ) ∧
    (∀ i (hi : i ∈ S),
      α * maxLoss d i S hi ≤ maxLoss d i (clusterOf c i) (mem_clusterOf c i)) ∧
    (∃ i, ∃ hi : i ∈ S,
      α * maxLoss d i S hi < maxLoss d i (clusterOf c i) (mem_clusterOf c i))

lemma inAlphaCore_comp_equiv {n k : ℕ} (d : Fin n → Fin n → ℝ) (α : ℝ)
    (σ : Fin k ≃ Fin k) (c : Fin n → Fin k) :
    InAlphaCore d α (σ ∘ c) ↔ InAlphaCore d α c := by
  simp only [InAlphaCore, clusterOf_comp_equiv]

/-- Any clustering that fails the strict-all `α`-core also fails the weak-plus-one-strict `α`-core
(for `n > 0`, `k > 0`, any qualifying deviating coalition has `|S| ≥ n / k > 0`, hence is nonempty). -/
lemma not_inWeakAlphaCore_of_not_inAlphaCore {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (d : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → Fin k)
    (h : ¬ InAlphaCore d α c) : ¬ InWeakAlphaCore d α c := by
  unfold InAlphaCore at h
  push Not at h
  rcases h with ⟨S, hcard, hstrict⟩
  intro hweak
  apply hweak
  have hpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  rcases hne with ⟨i0, hi0⟩
  exact ⟨S, hcard, fun i hi => le_of_lt (hstrict i hi), ⟨i0, hi0, hstrict i0 hi0⟩⟩

/-- Explicit set-partition formulation of a `k`-clustering `C = (C_1, ..., C_k)`
(empty clusters permitted), matching Section 2 of Caragiannis, Micha, Shah (2024). -/
structure KPartition (n k : ℕ) where
  clusters : Fin k → Finset (Fin n)
  disjoint : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (clusters t₁) (clusters t₂)
  cover : Finset.univ.biUnion clusters = Finset.univ

lemma KPartition.exists_cluster {n k : ℕ} (P : KPartition n k) (i : Fin n) :
    ∃ t : Fin k, i ∈ P.clusters t := by
  have hi : i ∈ Finset.univ.biUnion P.clusters := by rw [P.cover]; exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-- The unique cluster index of agent `i` in an explicit `KPartition`. -/
noncomputable def KPartition.clusterIdx {n k : ℕ} (P : KPartition n k) (i : Fin n) : Fin k :=
  Classical.choose (P.exists_cluster i)

lemma KPartition.mem_cluster_idx {n k : ℕ} (P : KPartition n k) (i : Fin n) :
    i ∈ P.clusters (P.clusterIdx i) :=
  Classical.choose_spec (P.exists_cluster i)

lemma KPartition.clusterIdx_eq_iff {n k : ℕ} (P : KPartition n k) (i : Fin n) (t : Fin k) :
    P.clusterIdx i = t ↔ i ∈ P.clusters t := by
  constructor
  · rintro rfl; exact P.mem_cluster_idx i
  · intro ht
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint _ _ hne) (P.mem_cluster_idx i) ht

lemma KPartition.clusters_clusterIdx_eq {n k : ℕ} (P : KPartition n k) (i : Fin n) :
    P.clusters (P.clusterIdx i) = clusterOf P.clusterIdx i := by
  ext j
  rw [mem_clusterOf_iff, P.clusterIdx_eq_iff]

/-- `α`-core directly on the explicit `KPartition` formulation. -/
def InAlphaCorePart {n k : ℕ} (d : Fin n → Fin n → ℝ) (α : ℝ) (P : KPartition n k) : Prop :=
  ¬ ∃ S : Finset (Fin n),
    (n : ℝ) / (k : ℝ) ≤ (S.card : ℝ) ∧
    ∀ i (hi : i ∈ S),
      α * maxLoss d i S hi < maxLoss d i (P.clusters (P.clusterIdx i)) (P.mem_cluster_idx i)

lemma inAlphaCorePart_iff {n k : ℕ} (d : Fin n → Fin n → ℝ) (α : ℝ) (P : KPartition n k) :
    InAlphaCorePart d α P ↔ InAlphaCore d α P.clusterIdx := by
  unfold InAlphaCorePart InAlphaCore
  have hcongr : ∀ i : Fin n,
      maxLoss d i (P.clusters (P.clusterIdx i)) (P.mem_cluster_idx i) =
      maxLoss d i (clusterOf P.clusterIdx i) (mem_clusterOf P.clusterIdx i) := by
    intro i
    simp only [maxLoss, P.clusters_clusterIdx_eq]
  simp only [hcongr]

end MaxLossCore
