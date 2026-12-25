/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MaxLossCore.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort

/-!
# Universal Core-Existence & Exact Minimality Reduction Theorems

Proves unconditionally in Pure Lean `v4.36.0` for positive `n, k : ℕ` (`0 < n`, `0 < k`) and
arbitrary symmetric non-negative distance functions `d : Fin n → Fin n → ℝ` with zero diagonal:
1. `core_exists_k_eq_one`: for all `n ≥ 1`, `k = 1` always admits a strict-all `1`-core clustering.
2. `core_exists_n_le_two_k`: for all `n ≥ 1`, `k ≥ 1` with `n ≤ 2 * k` (i.e., `⌈n / k⌉ ≤ 2`), a
   strict-all `1`-core clustering always exists, proved by greedy minimum-edge matching induction
   (no triangle inequality needed).
3. `core_exists_n_le_four`: every instance with `1 ≤ n ≤ 4` and `k ≥ 1` admits a strict-all `1`-core.
4. `strict_order_reduction`: for any `n, k` and any symmetric non-negative `d` with zero diagonal
   (allowing arbitrary ties or zero off-diagonal distances), if the `1`-core is empty, then there
   exists an edge-injective symmetric `ℕ`-valued weight `w` whose `1`-core is also empty.
5. `mindiam_wlog_reduction`: any strict edge-order with empty `1`-core can be vertex-relabeled to
   satisfy the exact five min-diameter symmetry-breaking predicates `(SB1)–(SB5)` used by our
   `lrat-check`-verified UNSAT certificates for `(5,2), (6,2), (7,2), (7,3), (8,2), (8,3), (9,4)`.
-/

@[expose] public section

namespace MaxLossCore

/-- A symmetric non-negative dissimilarity with zero diagonal (strictly more general than `IsMetric`:
triangle inequality is not required for any of the positive existence or reduction theorems). -/
structure IsSymDissim {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ d i j
  diag_zero : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i

lemma IsMetric.toIsSymDissim {n : ℕ} {d : Fin n → Fin n → ℝ} (h : IsMetric d) : IsSymDissim d where
  nonneg := h.nonneg
  diag_zero := h.diag_zero
  symm := h.symm

/-- **Theorem 1 (`k = 1`):** For any `n ≥ 1` and any `d`, the trivial 1-clustering lies in the `1`-core. -/
theorem core_exists_k_eq_one {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℝ) :
    ∃ c : Fin n → Fin 1, InCore d c := by
  refine ⟨fun _ => 0, ?_⟩
  intro ⟨S, hcard, hstrict⟩
  have hle : n ≤ S.card := by
    have h1 : (n : ℝ) ≤ (S.card : ℝ) := by simpa using hcard
    exact_mod_cast h1
  have hSuniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa [Fintype.card_fin] using hle))
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hn hle)
  rcases hne with ⟨i, hi⟩
  have hlt := hstrict i hi
  have hcl : clusterOf (fun _ : Fin n => (0 : Fin 1)) i = S := by
    rw [hSuniv]
    ext j
    simp [clusterOf]
  simp only [one_mul] at hlt
  have heq : maxLoss d i S hi = maxLoss d i (clusterOf (fun _ : Fin n => (0 : Fin 1)) i) (mem_clusterOf _ i) := by
    simp only [maxLoss, hcl]
  linarith

/-- Helper: when `n ≤ k`, putting every agent in its own singleton cluster yields `0` loss
for every agent, hence lies in the `1`-core for any non-negative `d` with zero diagonal. -/
theorem core_exists_n_le_k {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    {d : Fin n → Fin n → ℝ} (hd : IsSymDissim d) :
    ∃ c : Fin n → Fin k, InCore d c := by
  let c : Fin n → Fin k := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩
  refine ⟨c, ?_⟩
  intro ⟨S, hcard, hstrict⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    exact_mod_cast this
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (div_pos (by exact_mod_cast hn) hkpos) hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
  rcases hSne with ⟨i, hi⟩
  have hlt := hstrict i hi
  have hcl : clusterOf c i = {i} := by
    ext j
    simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c, Fin.ext_iff]
  have hlossC : maxLoss d i (clusterOf c i) (mem_clusterOf c i) = 0 := by
    have : maxLoss d i (clusterOf c i) (mem_clusterOf c i) = maxLoss d i {i} (by simp) := by
      simp only [maxLoss, hcl]
    rw [this]
    unfold maxLoss
    simp [hd.diag_zero]
  have hlossS : 0 ≤ maxLoss d i S hi := by
    calc (0 : ℝ) = d i i := (hd.diag_zero i).symm
      _ ≤ maxLoss d i S hi := le_maxLoss d i hi hi
  linarith

/-- **Theorem 2 (`n ≤ 2k`, Greedy Min-Edge Matching):** For ALL `n ≥ 1`, `k ≥ 1` with `n ≤ 2 * k`,
and ANY symmetric non-negative `d` with zero diagonal, there exists a `1`-core `k`-clustering. -/
theorem core_exists_n_le_two_k :
    ∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → n ≤ 2 * k →
      ∀ d : Fin n → Fin n → ℝ, IsSymDissim d →
        ∃ c : Fin n → Fin k, InCore d c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn k hk h2k d hd
    by_cases hnk : n ≤ k
    · exact core_exists_n_le_k hn hnk hd
    · push Not at hnk
      by_cases hk1 : k = 1
      · subst hk1
        exact core_exists_k_eq_one hn d
      · have hk2 : 2 ≤ k := by omega
        have hn3 : 3 ≤ n := by omega
        let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
        have hpairs_ne : pairs.Nonempty := by
          refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
          simp [pairs]
        obtain ⟨⟨u, v⟩, huv_mem, huv_min⟩ := Finset.exists_min_image pairs (fun p => d p.1 p.2) hpairs_ne
        have huv_ne : u ≠ v := (Finset.mem_filter.mp huv_mem).2
        let remSet : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ u ∧ x ≠ v)
        have hrem_card : remSet.card = n - 2 := by
          have hpair_card : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv_ne
          have hunion : remSet ∪ {u, v} = Finset.univ := by
            ext x
            simp only [remSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hdisj : Disjoint remSet {u, v} := by
            rw [Finset.disjoint_left]
            intro x hx
            simp only [remSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [hx.1, hx.2]
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin, hpair_card] at hsum
          omega
        let eRem : Fin (n - 2) ≃ remSet := (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
        let emb : Fin (n - 2) → Fin n := fun a => (eRem a).1
        have hemb_inj : Function.Injective emb := fun a b h => eRem.injective (Subtype.ext h)
        have hemb_ne_u : ∀ a, emb a ≠ u := fun a => (Finset.mem_filter.mp (eRem a).2).2.1
        have hemb_ne_v : ∀ a, emb a ≠ v := fun a => (Finset.mem_filter.mp (eRem a).2).2.2
        let d' : Fin (n - 2) → Fin (n - 2) → ℝ := fun a b => d (emb a) (emb b)
        have hd' : IsSymDissim d' := ⟨fun a b => hd.nonneg _ _, fun a => hd.diag_zero _, fun a b => hd.symm _ _⟩
        obtain ⟨c', hc'⟩ := ih (n - 2) (by omega) (by omega) (k - 1) (by omega) (by omega) d' hd'
        let liftK : Fin (k - 1) → Fin k := fun t => ⟨t.val + 1, by omega⟩
        let c : Fin n → Fin k := fun x =>
          if hx : x ≠ u ∧ x ≠ v then
            liftK (c' (eRem.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩))
          else
            ⟨0, hk⟩
        refine ⟨c, ?_⟩
        intro ⟨S, hcard, hstrict⟩
        have hcard2 : 2 ≤ S.card := by
          have hgt1 : (1 : ℝ) < (S.card : ℝ) := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            have : (1 : ℝ) < (n : ℝ) / (k : ℝ) := by
              rw [one_lt_div hkpos]
              exact_mod_cast hnk
            linarith
          have : 1 < S.card := by exact_mod_cast hgt1
          omega
        by_cases huvS : u ∈ S ∨ v ∈ S
        · have hcl_uv : ∀ x ∈ ({u, v} : Finset (Fin n)), clusterOf c x = {u, v} := by
            intro x hx
            have hcx : c x = ⟨0, hk⟩ := by
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · simp [c]
              · rw [Finset.mem_singleton.mp hx2]; simp [c]
            ext y
            simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and, hcx,
              Finset.mem_insert, Finset.mem_singleton]
            by_cases hy : y ≠ u ∧ y ≠ v
            · have hcy : c y = liftK (c' (eRem.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩)) :=
                by simp [c, hy]
              rw [hcy]
              constructor
              · intro h0
                have hval := congrArg Fin.val h0
                simp only [liftK] at hval
                omega
              · rintro (rfl | rfl)
                · exact absurd rfl hy.1
                · exact absurd rfl hy.2
            · have hcy : c y = ⟨0, hk⟩ := by simp [c, hy]
              rw [hcy]
              simp only [true_iff]
              tauto
          rcases huvS with huS | hvS
          · obtain ⟨w, hwS, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u
            have hmin : d u v ≤ d u w :=
              huv_min (u, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu.symm⟩)
            have hlossC : maxLoss d u (clusterOf c u) (mem_clusterOf c u) ≤ d u v := by
              rw [maxLoss_le_iff]
              intro j hj
              rw [hcl_uv u (by simp)] at hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rw [hd.diag_zero]; exact hd.nonneg _ _
              · rw [Finset.mem_singleton.mp hj2]
            have hlossS : d u w ≤ maxLoss d u S huS := le_maxLoss d u huS hwS
            have hlt := hstrict u huS
            linarith
          · obtain ⟨w, hwS, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
            have hmin : d u v ≤ d v w :=
              huv_min (v, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv.symm⟩)
            have hlossC : maxLoss d v (clusterOf c v) (mem_clusterOf c v) ≤ d u v := by
              rw [maxLoss_le_iff]
              intro j hj
              rw [hcl_uv v (by simp)] at hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rw [hd.symm]
              · rw [Finset.mem_singleton.mp hj2, hd.diag_zero]; exact hd.nonneg _ _
            have hlossS : d v w ≤ maxLoss d v S hvS := le_maxLoss d v hvS hwS
            have hlt := hstrict v hvS
            linarith
        · push Not at huvS
          rcases huvS with ⟨huNot, hvNot⟩
          let S' : Finset (Fin (n - 2)) := Finset.univ.filter (fun a => emb a ∈ S)
          have hS'card : S'.card = S.card := by
            refine Finset.card_bij (fun a _ => emb a) ?_ ?_ ?_
            · intro a ha; exact (Finset.mem_filter.mp ha).2
            · intro a₁ _ a₂ _ h; exact hemb_inj h
            · intro x hxS
              have hne : x ≠ u ∧ x ≠ v := ⟨fun h => huNot (h ▸ hxS), fun h => hvNot (h ▸ hxS)⟩
              refine ⟨eRem.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩⟩, ?_, ?_⟩
              · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, emb, Equiv.apply_symm_apply]
                exact hxS
              · simp [emb]
          apply hc'
          refine ⟨S', ?_, ?_⟩
          · rw [hS'card]
            have hle2 : ((n - 2 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 2 := by
              have hkp : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
              rw [div_le_iff₀ hkp]
              have : (n - 2 : ℕ) ≤ 2 * (k - 1) := by omega
              exact_mod_cast this
            have h2le : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard2
            linarith
          · intro a ha'
            have haS : emb a ∈ S := (Finset.mem_filter.mp ha').2
            have hlt := hstrict (emb a) haS
            have hS_eq : maxLoss d' a S' ha' = maxLoss d (emb a) S haS := by
              apply le_antisymm
              · rw [maxLoss_le_iff]
                intro b hb
                exact le_maxLoss d (emb a) haS (Finset.mem_filter.mp hb).2
              · rw [maxLoss_le_iff]
                intro y hyS
                have hne : y ≠ u ∧ y ≠ v := ⟨fun h => huNot (h ▸ hyS), fun h => hvNot (h ▸ hyS)⟩
                let b : Fin (n - 2) := eRem.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
                have hbS' : b ∈ S' := by
                  simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, emb, b, Equiv.apply_symm_apply]
                  exact hyS
                have hby : emb b = y := by simp [emb, b]
                rw [← hby]
                exact le_maxLoss d' a ha' hbS'
            have hC_eq : maxLoss d' a (clusterOf c' a) (mem_clusterOf c' a) =
                maxLoss d (emb a) (clusterOf c (emb a)) (mem_clusterOf c (emb a)) := by
              have hc_emb : ∀ b : Fin (n - 2), c (emb b) = liftK (c' b) := by
                intro b
                have hbne : emb b ≠ u ∧ emb b ≠ v := ⟨hemb_ne_u b, hemb_ne_v b⟩
                have h1 : c (emb b) = liftK (c' (eRem.symm ⟨emb b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbne⟩⟩)) := by
                  simp [c, hbne]
                rw [h1]
                congr 2
                exact (Equiv.symm_apply_eq eRem).mpr (Subtype.ext rfl)
              apply le_antisymm
              · rw [maxLoss_le_iff]
                intro b hb
                have hcb : c' b = c' a := (mem_clusterOf_iff c' a b).mp hb
                have hcb2 : c (emb b) = c (emb a) := by rw [hc_emb b, hc_emb a, hcb]
                exact le_maxLoss d (emb a) (mem_clusterOf c (emb a)) ((mem_clusterOf_iff c _ _).mpr hcb2)
              · rw [maxLoss_le_iff]
                intro y hy
                have hcy : c y = c (emb a) := (mem_clusterOf_iff c (emb a) y).mp hy
                rw [hc_emb a] at hcy
                have hyne : y ≠ u ∧ y ≠ v := by
                  by_contra hnot
                  have hcy0 : c y = ⟨0, hk⟩ := by simp [c, hnot]
                  rw [hcy0] at hcy
                  have hval := congrArg Fin.val hcy
                  simp only [liftK] at hval
                  omega
                let b : Fin (n - 2) := eRem.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyne⟩⟩
                have hby : emb b = y := by simp [emb, b]
                have hcb : c' b = c' a := by
                  rw [← hby, hc_emb b] at hcy
                  simp only [liftK, Fin.ext_iff] at hcy
                  exact Fin.ext (by omega)
                rw [← hby]
                exact le_maxLoss d' a (mem_clusterOf c' a) ((mem_clusterOf_iff c' a b).mpr hcb)
            rw [hS_eq, hC_eq]
            exact hlt

/-- **Corollary (`n ≤ 4`):** For every `1 ≤ n ≤ 4`, every `k ≥ 1`, and every symmetric non-negative
dissimilarity with zero diagonal, a `1`-core clustering always exists. -/
theorem core_exists_n_le_four {n k : ℕ} (hn : 0 < n) (hn4 : n ≤ 4) (hk : 0 < k)
    {d : Fin n → Fin n → ℝ} (hd : IsSymDissim d) :
    ∃ c : Fin n → Fin k, InCore d c := by
  by_cases hk1 : k = 1
  · subst hk1
    exact core_exists_k_eq_one hn d
  · exact core_exists_n_le_two_k n hn k hk (by omega) d hd

/-- An edge-injective symmetric `ℕ`-valued weight matrix (`w i i = 0`, `w i j > 0` for `i ≠ j`,
and distinct unordered edges have strictly distinct weights — representing a strict total order
on `E(K_n)`). -/
structure IsStrictEdgeOrder {n : ℕ} (w : Fin n → Fin n → ℕ) : Prop where
  diag_zero : ∀ i, w i i = 0
  symm : ∀ i j, w i j = w j i
  pos_of_ne : ∀ i j, i ≠ j → 0 < w i j
  edge_inj : ∀ i₁ j₁ i₂ j₂, i₁ < j₁ → i₂ < j₂ → w i₁ j₁ = w i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂

/-- Canonical `ℕ` index of an unordered pair `{i, j}` in `Fin n`. -/
def pairCode {n : ℕ} (i j : Fin n) : ℕ :=
  min i.val j.val * n + max i.val j.val

lemma pairCode_symm {n : ℕ} (i j : Fin n) : pairCode i j = pairCode j i := by
  unfold pairCode
  rw [min_comm, max_comm]

lemma pairCode_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : pairCode i₁ j₁ = pairCode i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold pairCode at heq
  have h1v : i₁.val ≤ j₁.val := le_of_lt h₁
  have h2v : i₂.val ≤ j₂.val := le_of_lt h₂
  rw [min_eq_left h1v, max_eq_right h1v, min_eq_left h2v, max_eq_right h2v] at heq
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
  have hi : i₁.val = i₂.val := by
    have hq := congrArg (· / n) heq
    rw [Nat.mul_comm i₁.val n, Nat.mul_comm i₂.val n,
        Nat.mul_add_div hn, Nat.mul_add_div hn,
        Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt] at hq
    omega
  have hj : j₁.val = j₂.val := by
    rw [hi] at heq
    omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- **Theorem 3 (Exact Strict-Total-Order Reduction via Lexicographic Tie-Breaking):**
For ANY `n, k` and ANY symmetric non-negative `d : Fin n → Fin n → ℝ` with zero diagonal
(allowing arbitrary ties and even zero off-diagonal distances), if `d` has NO `1`-core
`k`-clustering, then there exists a strict total order on unordered edges (realized by
`w : Fin n → Fin n → ℕ` satisfying `IsStrictEdgeOrder w`) whose `1`-core is ALSO empty. -/
theorem strict_order_reduction {n k : ℕ} {d : Fin n → Fin n → ℝ} (hd : IsSymDissim d)
    (hempty : ∀ c : Fin n → Fin k, ¬ InCore d c) :
    ∃ w : Fin n → Fin n → ℕ, IsStrictEdgeOrder w ∧
      ∀ c : Fin n → Fin k, ¬ InCore (fun i j => (w i j : ℝ)) c := by
  let allEdges : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let lexLt (i j a b : Fin n) : Prop :=
    d a b < d i j ∨ (d a b = d i j ∧ pairCode a b < pairCode i j)
  classical
  let w : Fin n → Fin n → ℕ := fun i j =>
    if i = j then 0
    else 1 + (allEdges.filter (fun p => lexLt i j p.1 p.2)).card
  have hw_symm : ∀ i j, w i j = w j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [w, hij, hji, ite_false]
      congr 2
      ext p
      simp only [Finset.mem_filter, lexLt, hd.symm i j, pairCode_symm i j]
  have hw_mono : ∀ i₁ j₁ i₂ j₂, i₁ ≠ j₁ → i₂ ≠ j₂ →
      lexLt i₂ j₂ i₁ j₁ → w i₁ j₁ < w i₂ j₂ := by
    intro i₁ j₁ i₂ j₂ hne₁ hne₂ hlex
    simp only [w, hne₁, hne₂, ite_false]
    have hsub : allEdges.filter (fun p => lexLt i₁ j₁ p.1 p.2) ⊂
        allEdges.filter (fun p => lexLt i₂ j₂ p.1 p.2) := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rcases hp.2 with h1 | ⟨h1e, h1c⟩ <;> rcases hlex with h2 | ⟨h2e, h2c⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, lt_trans h1c h2c⟩
      · intro heq
        let p₁ : Fin n × Fin n := if i₁ < j₁ then (i₁, j₁) else (j₁, i₁)
        have hp1_all : p₁ ∈ allEdges := by
          simp only [allEdges, Finset.mem_filter, Finset.mem_univ, true_and, p₁]
          split_ifs with hlt
          · exact hlt
          · exact lt_of_le_of_ne (not_lt.mp hlt) hne₁.symm
        have hp1_d : d p₁.1 p₁.2 = d i₁ j₁ := by
          simp only [p₁]; split_ifs; rfl; exact hd.symm _ _
        have hp1_c : pairCode p₁.1 p₁.2 = pairCode i₁ j₁ := by
          simp only [p₁]; split_ifs; rfl; exact pairCode_symm _ _
        have hp1_rhs : p₁ ∈ allEdges.filter (fun p => lexLt i₂ j₂ p.1 p.2) := by
          simp only [Finset.mem_filter, lexLt, hp1_d, hp1_c]
          exact ⟨hp1_all, hlex⟩
        rw [← heq] at hp1_rhs
        simp only [Finset.mem_filter, lexLt, hp1_d, hp1_c, lt_self_iff_false, and_false, or_self] at hp1_rhs
    have hclt := Finset.card_lt_card hsub
    omega
  have hw_strict : IsStrictEdgeOrder w := by
    refine ⟨fun i => by simp [w], hw_symm, fun i j hij => by simp [w, hij], ?_⟩
    intro i₁ j₁ i₂ j₂ h₁ h₂ hweq
    by_contra hne
    have hpc_ne : pairCode i₁ j₁ ≠ pairCode i₂ j₂ := fun h => hne (pairCode_inj h₁ h₂ h)
    have hcmp : lexLt i₂ j₂ i₁ j₁ ∨ lexLt i₁ j₁ i₂ j₂ := by
      rcases lt_trichotomy (d i₁ j₁) (d i₂ j₂) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases lt_trichotomy (pairCode i₁ j₁) (pairCode i₂ j₂) with hclt | hceq | hcgt
        · exact Or.inl (Or.inr ⟨heq, hclt⟩)
        · exact absurd hceq hpc_ne
        · exact Or.inr (Or.inr ⟨heq.symm, hcgt⟩)
      · exact Or.inr (Or.inl hgt)
    rcases hcmp with h | h
    · have := hw_mono i₁ j₁ i₂ j₂ (ne_of_lt h₁) (ne_of_lt h₂) h; omega
    · have := hw_mono i₂ j₂ i₁ j₁ (ne_of_lt h₂) (ne_of_lt h₁) h; omega
  refine ⟨w, hw_strict, ?_⟩
  intro c hcoreW
  apply hempty c
  intro ⟨S, hcard, hstrict⟩
  apply hcoreW
  refine ⟨S, hcard, ?_⟩
  intro i hi
  have hlt := hstrict i hi
  rw [one_mul] at hlt ⊢
  obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ :=
    Finset.exists_mem_eq_sup' ⟨i, mem_clusterOf c i⟩ (fun j => d i j)
  have hjstar_gt : ∀ j ∈ S, d i j < d i jstar := by
    intro j hj
    calc d i j ≤ maxLoss d i S hi := le_maxLoss d i hi hj
      _ < maxLoss d i (clusterOf c i) (mem_clusterOf c i) := hlt
      _ = d i jstar := hjstar_eq
  have hjstar_ne : i ≠ jstar := by
    intro heq
    have := hjstar_gt i hi
    rw [← heq] at this
    exact lt_irrefl _ this
  have hw_lt : ∀ j ∈ S, (w i j : ℝ) < (w i jstar : ℝ) := by
    intro j hj
    by_cases hij : i = j
    · subst hij
      rw [hw_strict.diag_zero]
      exact_mod_cast hw_strict.pos_of_ne i jstar hjstar_ne
    · exact_mod_cast hw_mono i j i jstar hij hjstar_ne (Or.inl (hjstar_gt j hj))
  calc maxLoss (fun a b => (w a b : ℝ)) i S hi
      < (w i jstar : ℝ) := (maxLoss_lt_iff (fun a b => (w a b : ℝ)) i hi).mpr hw_lt
    _ ≤ maxLoss (fun a b => (w a b : ℝ)) i (clusterOf c i) (mem_clusterOf c i) :=
        le_maxLoss (fun a b => (w a b : ℝ)) i (mem_clusterOf c i) hjstar_mem

/-- The exact five min-diameter WLOG symmetry-breaking predicates `(SB1)–(SB5)` used by our
`lrat-check`-verified UNSAT certificates for `(n, k)` with `τ = ⌈n/k⌉ ≥ 3`. -/
def SatisfiesMinDiamSB {n : ℕ} (τ : ℕ) (hτ3 : 3 ≤ τ) (hτn : τ ≤ n)
    (w : Fin n → Fin n → ℕ) : Prop :=
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  (∀ i j : Fin n, i.val < τ → j.val < τ → i < j → ¬ (i = v0 ∧ j = v1) → w i j < w v0 v1) ∧
  (∀ S : Finset (Fin n), S.card = τ → ¬ (v0 ∈ S ∧ v1 ∈ S) →
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ w v0 v1 < w i j) ∧
  (∀ j : ℕ, (hj1 : 2 ≤ j) → (hj2 : j + 1 < τ) →
    w v0 ⟨j, by omega⟩ < w v0 ⟨j + 1, by omega⟩) ∧
  (∀ j : ℕ, (hj1 : τ ≤ j) → (hj2 : j + 1 < n) →
    w v0 ⟨j, by omega⟩ < w v0 ⟨j + 1, by omega⟩) ∧
  (∀ j : ℕ, (hj1 : 2 ≤ j) → (hj2 : j < τ) →
    w v0 v2 < w v1 ⟨j, by omega⟩)

/-- Relabeling vertices by any permutation preserves empty `1`-core. -/
lemma empty_core_perm {n k : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (hempty : ∀ c : Fin n → Fin k, ¬ InCore d c) :
    ∀ c : Fin n → Fin k, ¬ InCore (fun i j => d (π i) (π j)) c := by
  intro c hcore
  apply hempty (c ∘ π.symm)
  intro ⟨S, hcard, hstrict⟩
  apply hcore
  let S' : Finset (Fin n) := S.map π.symm.toEmbedding
  refine ⟨S', ?_, ?_⟩
  · simpa [S'] using hcard
  · intro i hi'
    have hπi : π i ∈ S := by
      rcases Finset.mem_map.mp hi' with ⟨x, hx, hxeq⟩
      have : x = π i := by simpa using congrArg π hxeq
      exact this ▸ hx
    have hlt := hstrict (π i) hπi
    have hS_eq : maxLoss (fun a b => d (π a) (π b)) i S' hi' = maxLoss d (π i) S hπi := by
      apply le_antisymm
      · rw [maxLoss_le_iff]
        intro j hj
        rcases Finset.mem_map.mp hj with ⟨x, hx, rfl⟩
        simpa using le_maxLoss d (π i) hπi hx
      · rw [maxLoss_le_iff]
        intro x hx
        have hx' : π.symm x ∈ S' := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        simpa using le_maxLoss (fun a b => d (π a) (π b)) i hi' hx'
    have hC_eq : maxLoss (fun a b => d (π a) (π b)) i (clusterOf c i) (mem_clusterOf c i) =
        maxLoss d (π i) (clusterOf (c ∘ π.symm) (π i)) (mem_clusterOf _ _) := by
      apply le_antisymm
      · rw [maxLoss_le_iff]
        intro j hj
        have hcj : c j = c i := (mem_clusterOf_iff c i j).mp hj
        have hmem : π j ∈ clusterOf (c ∘ π.symm) (π i) := by
          rw [mem_clusterOf_iff]; simp [Function.comp, hcj]
        exact le_maxLoss d (π i) (mem_clusterOf _ _) hmem
      · rw [maxLoss_le_iff]
        intro x hx
        have hcx : c (π.symm x) = c i := by
          simpa [Function.comp] using (mem_clusterOf_iff (c ∘ π.symm) (π i) x).mp hx
        have hmem : π.symm x ∈ clusterOf c i := (mem_clusterOf_iff c i _).mpr hcx
        simpa using le_maxLoss (fun a b => d (π a) (π b)) i (mem_clusterOf c i) hmem
    rw [hS_eq, hC_eq]
    exact hlt

/-- **Theorem 4 (Airtight WLOG Min-Diameter Symmetry Breaking):**
For any `3 ≤ τ ≤ n` and any strict edge-order `w` on `Fin n`, there exists a vertex permutation
`π : Equiv.Perm (Fin n)` such that `w'(i, j) = w(π i, π j)` is a strict edge-order satisfying
all five symmetry-breaking predicates `(SB1)–(SB5)`. -/
theorem mindiam_wlog_reduction {n τ : ℕ} (hτ3 : 3 ≤ τ) (hτn : τ ≤ n)
    {w : Fin n → Fin n → ℕ} (hw : IsStrictEdgeOrder w) :
    ∃ π : Equiv.Perm (Fin n),
      IsStrictEdgeOrder (fun i j => w (π i) (π j)) ∧
      SatisfiesMinDiamSB τ hτ3 hτn (fun i j => w (π i) (π j)) := by
  classical
  -- Unordered edge injectivity helper
  have hw_ne_of_ne_set : ∀ a b c e : Fin n, a ≠ b → c ≠ e →
      ({a, b} : Finset (Fin n)) ≠ {c, e} → w a b ≠ w c e := by
    intro a b c e hab hce hset hweq
    have hnorm : ∀ x y : Fin n, x ≠ y → ∃ p q : Fin n, p < q ∧ w p q = w x y ∧ ({p, q} : Finset (Fin n)) = {x, y} := by
      intro x y hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, rfl, rfl⟩
      · exact ⟨y, x, hgt, hw.symm y x, Finset.pair_comm y x⟩
    obtain ⟨p₁, q₁, hlt₁, heq₁, hs₁⟩ := hnorm a b hab
    obtain ⟨p₂, q₂, hlt₂, heq₂, hs₂⟩ := hnorm c e hce
    have hpeq : w p₁ q₁ = w p₂ q₂ := by rw [heq₁, heq₂, hweq]
    have ⟨hp, hq⟩ := hw.edge_inj p₁ q₁ p₂ q₂ hlt₁ hlt₂ hpeq
    apply hset
    rw [← hs₁, ← hs₂, hp, hq]
  -- Diameter of a nonempty Finset S
  let diam (S : Finset (Fin n)) : ℕ :=
    (S ×ˢ S).sup (fun p => w p.1 p.2)
  have hdiam_le : ∀ S : Finset (Fin n), ∀ a ∈ S, ∀ b ∈ S, w a b ≤ diam S := fun S a ha b hb =>
    Finset.le_sup (b := (a, b)) (f := fun p : Fin n × Fin n => w p.1 p.2) (Finset.mem_product.mpr ⟨ha, hb⟩)
  have hdiam_attained : ∀ S : Finset (Fin n), 2 ≤ S.card →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ w a b = diam S := by
    intro S hS2
    have hne : (S ×ˢ S).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩⟩
    obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := Finset.exists_max_image (S ×ˢ S) (fun p => w p.1 p.2) hne
    have hdeq : diam S = w a b := by
      apply le_antisymm
      · exact Finset.sup_le (fun p hp => hab_max p hp)
      · exact Finset.le_sup (f := fun p : Fin n × Fin n => w p.1 p.2) hab_mem
    have ha : a ∈ S := (Finset.mem_product.mp hab_mem).1
    have hb : b ∈ S := (Finset.mem_product.mp hab_mem).2
    have hab_ne : a ≠ b := by
      intro heq
      subst heq
      obtain ⟨y, hy, hya⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
      have hpos : 0 < w a y := hw.pos_of_ne a y hya.symm
      have hle : w a y ≤ w a a := hab_max (a, y) (Finset.mem_product.mpr ⟨ha, hy⟩)
      rw [hw.diag_zero] at hle
      omega
    exact ⟨a, ha, b, hb, hab_ne, hdeq.symm⟩
  -- Pick S* of size τ minimizing diam(S*)
  let tauSets : Finset (Finset (Fin n)) := Finset.univ.powersetCard τ
  have htau_ne : tauSets.Nonempty := by
    obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hτn)
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩⟩
  obtain ⟨Sstar, hSstar_mem, hSstar_min⟩ := Finset.exists_min_image tauSets diam htau_ne
  have hSstar_card : Sstar.card = τ := (Finset.mem_powersetCard.mp hSstar_mem).2
  obtain ⟨u, huS, v, hvS, huv_ne, huv_diam⟩ := hdiam_attained Sstar (by omega)
  -- Let R := Sstar \ {u, v} (size τ - 2 ≥ 1) and O := univ \ Sstar (size n - τ)
  let R : Finset (Fin n) := Sstar.filter (fun x => x ≠ u ∧ x ≠ v)
  have hR_card : R.card = τ - 2 := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ Sstar := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact huS
      · rw [Finset.mem_singleton.mp hx2]; exact hvS
    have hunion : R ∪ {u, v} = Sstar := by
      ext x
      simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hx, _⟩ | rfl | rfl) <;> assumption
      · intro hx; by_cases h : x ≠ u ∧ x ≠ v
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (by tauto)
    have hdisj : Disjoint R {u, v} := by
      rw [Finset.disjoint_left]; intro x hx
      simp only [R, Finset.mem_filter] at hx; simp [hx.2.1, hx.2.2]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hSstar_card, Finset.card_pair huv_ne] at hsum
    omega
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  -- Pick the unique minimum edge between {u, v} and R; set (u0, u1) so that min edge is incident to u0!
  let cutEdges : Finset (Fin n × Fin n) := ({u, v} : Finset (Fin n)) ×ˢ R
  have hcut_ne : cutEdges.Nonempty := Finset.Nonempty.product (by simp) hR_ne
  obtain ⟨⟨aMin, rMin⟩, hmin_mem, hmin_le⟩ := Finset.exists_min_image cutEdges (fun p => w p.1 p.2) hcut_ne
  have haMin_uv : aMin = u ∨ aMin = v := by
    have := (Finset.mem_product.mp hmin_mem).1
    simpa using this
  let u0 : Fin n := if aMin = u then u else v
  let u1 : Fin n := if aMin = u then v else u
  have hu01_set : ({u0, u1} : Finset (Fin n)) = {u, v} := by
    rcases haMin_uv with h | h <;> simp [u0, u1, h, huv_ne.symm, Finset.pair_comm]
  have hu01_ne : u0 ≠ u1 := by
    rcases haMin_uv with h | h <;> simp [u0, u1, h, huv_ne, huv_ne.symm]
  have hu0_eq : u0 = aMin := by
    rcases haMin_uv with h | h <;> simp [u0, h, huv_ne.symm]
  have hu01_w : w u0 u1 = diam Sstar := by
    rcases haMin_uv with h | h
    · simp [u0, u1, h, huv_diam]
    · simp [u0, u1, h, huv_ne.symm, hw.symm, huv_diam]
  -- Sort R by w u0 ·, and sort O := univ \ Sstar by w u0 ·
  let O : Finset (Fin n) := Finset.univ.filter (fun x => x ∉ Sstar)
  have hO_card : O.card = n - τ := by
    have hunion : O ∪ Sstar = Finset.univ := by
      ext x; simp only [O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint O Sstar := by
      rw [Finset.disjoint_left]; intro x hx; exact (Finset.mem_filter.mp hx).2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hSstar_card] at hsum
    omega
  -- Order-preserving enumerations of R and O via their strictly injective key `fun x => w u0 x`!
  have hkey_inj : ∀ x y : Fin n, x ≠ u0 → y ≠ u0 → w u0 x = w u0 y → x = y := by
    intro x y hxu hyu hweq
    by_contra hxy
    apply hw_ne_of_ne_set u0 x u0 y hxu.symm hyu.symm _ hweq
    intro hset
    have hx_in : x ∈ ({u0, y} : Finset (Fin n)) := hset ▸ (by simp)
    rcases Finset.mem_insert.mp hx_in with h1 | h2
    · exact hxu h1
    · exact hxy (Finset.mem_singleton.mp h2)
  let Rimg : Finset ℕ := R.image (fun x => w u0 x)
  have hRimg_card : Rimg.card = τ - 2 := by
    rw [Finset.card_image_of_injOn, hR_card]
    intro x hx y hy hxy
    have hxu : x ≠ u0 := by
      have hx' := (Finset.mem_filter.mp hx).2
      rcases haMin_uv with h | h <;> simp [u0, h, huv_ne.symm, hx'.1, hx'.2]
    have hyu : y ≠ u0 := by
      have hy' := (Finset.mem_filter.mp hy).2
      rcases haMin_uv with h | h <;> simp [u0, h, huv_ne.symm, hy'.1, hy'.2]
    exact hkey_inj x y hxu hyu hxy
  let Oimg : Finset ℕ := O.image (fun x => w u0 x)
  have hOimg_card : Oimg.card = n - τ := by
    rw [Finset.card_image_of_injOn, hO_card]
    intro x hx y hy hxy
    have hu0S : u0 ∈ Sstar := by
      rcases haMin_uv with h | h <;> simp [u0, h, huv_ne.symm, huS, hvS]
    have hxu : x ≠ u0 := fun h => (Finset.mem_filter.mp hx).2 (h ▸ hu0S)
    have hyu : y ≠ u0 := fun h => (Finset.mem_filter.mp hy).2 (h ▸ hu0S)
    exact hkey_inj x y hxu hyu hxy
  let Rord : Fin (τ - 2) ↪o ℕ := Rimg.orderEmbOfFin hRimg_card
  let Oord : Fin (n - τ) ↪o ℕ := Oimg.orderEmbOfFin hOimg_card
  -- Recover the unique element of R (resp. O) attaining Rord j (resp. Oord j)
  have hR_ex : ∀ j : Fin (τ - 2), ∃ x ∈ R, w u0 x = Rord j := fun j =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem Rimg hRimg_card j)
  have hO_ex : ∀ j : Fin (n - τ), ∃ x ∈ O, w u0 x = Oord j := fun j =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem Oimg hOimg_card j)
  let rFun : Fin (τ - 2) → Fin n := fun j => Classical.choose (hR_ex j)
  let oFun : Fin (n - τ) → Fin n := fun j => Classical.choose (hO_ex j)
  have hrFun_mem : ∀ j, rFun j ∈ R := fun j => (Classical.choose_spec (hR_ex j)).1
  have hrFun_w : ∀ j, w u0 (rFun j) = Rord j := fun j => (Classical.choose_spec (hR_ex j)).2
  have hoFun_mem : ∀ j, oFun j ∈ O := fun j => (Classical.choose_spec (hO_ex j)).1
  have hoFun_w : ∀ j, w u0 (oFun j) = Oord j := fun j => (Classical.choose_spec (hO_ex j)).2
  -- Assemble f : Fin n → Fin n and prove it is injective (hence a Perm (Fin n)!)
  let f : Fin n → Fin n := fun idx =>
    if h0 : idx.val = 0 then u0
    else if h1 : idx.val = 1 then u1
    else if hR : idx.val < τ then rFun ⟨idx.val - 2, by omega⟩
    else oFun ⟨idx.val - τ, by omega⟩
  have hr_ne_u0 : ∀ j, rFun j ≠ u0 := by
    intro j
    have hm := (Finset.mem_filter.mp (hrFun_mem j)).2
    rcases haMin_uv with h | h <;> simp [u0, h, huv_ne.symm, hm.1, hm.2]
  have hr_ne_u1 : ∀ j, rFun j ≠ u1 := by
    intro j
    have hm := (Finset.mem_filter.mp (hrFun_mem j)).2
    rcases haMin_uv with h | h <;> simp [u1, h, huv_ne.symm, hm.1, hm.2]
  have hu0S : u0 ∈ Sstar := by rcases haMin_uv with h | h <;> simp [u0, h, huv_ne.symm, huS, hvS]
  have hu1S : u1 ∈ Sstar := by rcases haMin_uv with h | h <;> simp [u1, h, huv_ne.symm, huS, hvS]
  have hrS : ∀ j, rFun j ∈ Sstar := fun j => (Finset.mem_filter.mp (hrFun_mem j)).1
  have hoNotS : ∀ j, oFun j ∉ Sstar := fun j => (Finset.mem_filter.mp (hoFun_mem j)).2
  have hf_val0 : ∀ a : Fin n, a.val = 0 → f a = u0 := fun a h => by simp [f, h]
  have hf_val1 : ∀ a : Fin n, a.val = 1 → f a = u1 := fun a h => by
    simp [f, h]
  have hf_valR : ∀ (a : Fin n) (_ : a.val ≠ 0) (_ : a.val ≠ 1) (hR : a.val < τ),
      f a = rFun ⟨a.val - 2, by omega⟩ :=
    fun a h0 h1 hR => by simp [f, h0, h1, hR]
  have hf_valO : ∀ (a : Fin n) (hR : ¬ a.val < τ),
      f a = oFun ⟨a.val - τ, by have := a.isLt; omega⟩ := fun a hR => by
    have h0 : a.val ≠ 0 := by omega
    have h1 : a.val ≠ 1 := by omega
    simp [f, h0, h1, hR]
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha0 : a.val = 0
    · rw [hf_val0 a ha0] at hab
      by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · by_cases hb1 : b.val = 1
        · rw [hf_val1 b hb1] at hab; exact absurd hab hu01_ne
        · by_cases hbR : b.val < τ
          · rw [hf_valR b hb0 hb1 hbR] at hab; exact absurd hab.symm (hr_ne_u0 _)
          · rw [hf_valO b hbR] at hab; exact absurd (hab ▸ hu0S) (hoNotS _)
    · by_cases hb0 : b.val = 0
      · rw [hf_val0 b hb0] at hab
        by_cases ha1 : a.val = 1
        · rw [hf_val1 a ha1] at hab; exact absurd hab.symm hu01_ne
        · by_cases haR : a.val < τ
          · rw [hf_valR a ha0 ha1 haR] at hab; exact absurd hab (hr_ne_u0 _)
          · rw [hf_valO a haR] at hab; exact absurd (hab.symm ▸ hu0S) (hoNotS _)
      · by_cases ha1 : a.val = 1
        · rw [hf_val1 a ha1] at hab
          by_cases hb1 : b.val = 1
          · exact Fin.ext (by omega)
          · by_cases hbR : b.val < τ
            · rw [hf_valR b hb0 hb1 hbR] at hab; exact absurd hab.symm (hr_ne_u1 _)
            · rw [hf_valO b hbR] at hab; exact absurd (hab ▸ hu1S) (hoNotS _)
        · by_cases hb1 : b.val = 1
          · rw [hf_val1 b hb1] at hab
            by_cases haR : a.val < τ
            · rw [hf_valR a ha0 ha1 haR] at hab; exact absurd hab (hr_ne_u1 _)
            · rw [hf_valO a haR] at hab; exact absurd (hab.symm ▸ hu1S) (hoNotS _)
          · by_cases haR : a.val < τ <;> by_cases hbR : b.val < τ
            · rw [hf_valR a ha0 ha1 haR, hf_valR b hb0 hb1 hbR] at hab
              have hweq : Rord ⟨a.val - 2, by omega⟩ = Rord ⟨b.val - 2, by omega⟩ := by
                rw [← hrFun_w, ← hrFun_w, hab]
              have hidx : a.val - 2 = b.val - 2 := congrArg Fin.val (Rord.injective hweq)
              exact Fin.ext (by omega)
            · rw [hf_valR a ha0 ha1 haR, hf_valO b hbR] at hab
              exact absurd (hab ▸ hrS _) (hoNotS _)
            · rw [hf_valO a haR, hf_valR b hb0 hb1 hbR] at hab
              exact absurd (hab.symm ▸ hrS _) (hoNotS _)
            · rw [hf_valO a haR, hf_valO b hbR] at hab
              have hweq : Oord ⟨a.val - τ, by omega⟩ = Oord ⟨b.val - τ, by omega⟩ := by
                rw [← hoFun_w, ← hoFun_w, hab]
              have hidx : a.val - τ = b.val - τ := congrArg Fin.val (Oord.injective hweq)
              exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  have hπ_eq : ∀ i, π i = f i := fun _ => rfl
  refine ⟨π, ?_, ?_⟩
  · -- Strict edge-order preserved under permutation π
    refine ⟨fun i => hw.diag_zero _, fun i j => hw.symm _ _,
      fun i j hij => hw.pos_of_ne _ _ (fun h => hij (π.injective h)), ?_⟩
    intro i₁ j₁ i₂ j₂ h₁ h₂ hweq
    by_contra hne
    have hset : ({π i₁, π j₁} : Finset (Fin n)) ≠ {π i₂, π j₂} := by
      intro hs
      have h1_in : π i₁ ∈ ({π i₂, π j₂} : Finset (Fin n)) := hs ▸ (by simp)
      have h2_in : π j₁ ∈ ({π i₂, π j₂} : Finset (Fin n)) := hs ▸ (by simp)
      rcases Finset.mem_insert.mp h1_in with ha | ha
      · have hi : i₁ = i₂ := π.injective ha
        rcases Finset.mem_insert.mp h2_in with hb | hb
        · have : j₁ = i₂ := π.injective hb; omega
        · have hj : j₁ = j₂ := π.injective (Finset.mem_singleton.mp hb)
          exact hne ⟨hi, hj⟩
      · have hi : i₁ = j₂ := π.injective (Finset.mem_singleton.mp ha)
        rcases Finset.mem_insert.mp h2_in with hb | hb
        · have hj : j₁ = i₂ := π.injective hb; omega
        · have hj : j₁ = j₂ := π.injective (Finset.mem_singleton.mp hb); omega
    exact hw_ne_of_ne_set (π i₁) (π j₁) (π i₂) (π j₂)
      (fun h => ne_of_lt h₁ (π.injective h))
      (fun h => ne_of_lt h₂ (π.injective h)) hset hweq
  · -- Prove (SB1)–(SB5) for π!
    have hπ0 : π ⟨0, by omega⟩ = u0 := by simp [hπ_eq, f]
    have hπ1 : π ⟨1, by omega⟩ = u1 := by simp [hπ_eq, f]
    have hπ_lt_tau : ∀ i : Fin n, i.val < τ → π i ∈ Sstar := by
      intro i hi
      rw [hπ_eq]; simp only [f]
      split_ifs
      · exact hu0S
      · exact hu1S
      · exact hrS _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- (SB1)
      intro i j hi hj hij hnot01
      dsimp only
      rw [hπ0, hπ1, hu01_w]
      have hle : w (π i) (π j) ≤ diam Sstar := hdiam_le Sstar (π i) (hπ_lt_tau i hi) (π j) (hπ_lt_tau j hj)
      have hne_w : w (π i) (π j) ≠ w u0 u1 := by
        apply hw_ne_of_ne_set (π i) (π j) u0 u1 (fun h => ne_of_lt hij (π.injective h)) hu01_ne
        intro hset
        have hi_in : π i ∈ ({u0, u1} : Finset (Fin n)) := hset ▸ (by simp)
        have hj_in : π j ∈ ({u0, u1} : Finset (Fin n)) := hset ▸ (by simp)
        rw [← hπ0, ← hπ1] at hi_in hj_in
        rcases Finset.mem_insert.mp hi_in with hia | hib
        · have hi0 : i = ⟨0, by omega⟩ := π.injective hia
          rcases Finset.mem_insert.mp hj_in with hja | hjb
          · have hj0 : j = ⟨0, by omega⟩ := π.injective hja
            have h1 : i.val = 0 := congrArg Fin.val hi0
            have h2 : j.val = 0 := congrArg Fin.val hj0
            have hlt : i.val < j.val := hij
            omega
          · have hj1 : j = ⟨1, by omega⟩ := π.injective (Finset.mem_singleton.mp hjb)
            exact hnot01 ⟨hi0, hj1⟩
        · have hi1 : i = ⟨1, by omega⟩ := π.injective (Finset.mem_singleton.mp hib)
          rcases Finset.mem_insert.mp hj_in with hja | hjb
          · have hj0 : j = ⟨0, by omega⟩ := π.injective hja
            have h1 : i.val = 1 := congrArg Fin.val hi1
            have h2 : j.val = 0 := congrArg Fin.val hj0
            have hlt : i.val < j.val := hij
            omega
          · have hj1 : j = ⟨1, by omega⟩ := π.injective (Finset.mem_singleton.mp hjb)
            have h1 : i.val = 1 := congrArg Fin.val hi1
            have h2 : j.val = 1 := congrArg Fin.val hj1
            have hlt : i.val < j.val := hij
            omega
      rw [hu01_w] at hne_w
      exact lt_of_le_of_ne hle hne_w
    · -- (SB2)
      intro S hScard hnot01
      let Simg : Finset (Fin n) := S.map π.toEmbedding
      have hSimg_card : Simg.card = τ := by simpa [Simg] using hScard
      have hSimg_mem : Simg ∈ tauSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSimg_card⟩
      have hmin_le' : diam Sstar ≤ diam Simg := hSstar_min Simg hSimg_mem
      obtain ⟨a, ha_img, b, hb_img, hab_ne, hab_diam⟩ := hdiam_attained Simg (by omega)
      rcases Finset.mem_map.mp ha_img with ⟨ia, hia, rfl⟩
      rcases Finset.mem_map.mp hb_img with ⟨ib, hib, rfl⟩
      have hiab_ne : ia ≠ ib := fun h => hab_ne (congrArg π h)
      have hne_w : w (π ia) (π ib) ≠ w u0 u1 := by
        apply hw_ne_of_ne_set (π ia) (π ib) u0 u1 hab_ne hu01_ne
        intro hset
        have hu0_in : u0 ∈ ({π ia, π ib} : Finset (Fin n)) := hset.symm ▸ (by simp)
        have hu1_in : u1 ∈ ({π ia, π ib} : Finset (Fin n)) := hset.symm ▸ (by simp)
        rw [← hπ0] at hu0_in
        rw [← hπ1] at hu1_in
        have hv0S : ⟨0, by omega⟩ ∈ S := by
          rcases Finset.mem_insert.mp hu0_in with h | h
          · exact (π.injective h) ▸ hia
          · exact (π.injective (Finset.mem_singleton.mp h)) ▸ hib
        have hv1S : ⟨1, by omega⟩ ∈ S := by
          rcases Finset.mem_insert.mp hu1_in with h | h
          · exact (π.injective h) ▸ hia
          · exact (π.injective (Finset.mem_singleton.mp h)) ▸ hib
        exact hnot01 ⟨hv0S, hv1S⟩
      dsimp only
      rw [hπ0, hπ1, hu01_w]
      have hlt : diam Sstar < w (π ia) (π ib) := by
        simp only [Equiv.coe_toEmbedding] at hab_diam
        rw [hu01_w] at hne_w
        omega
      rcases lt_or_gt_of_ne hiab_ne with h1 | h2
      · exact ⟨ia, hia, ib, hib, h1, hlt⟩
      · exact ⟨ib, hib, ia, hia, h2, by rw [hw.symm]; exact hlt⟩
    · -- (SB3): d(0, j) < d(0, j+1) for 2 ≤ j, j + 1 < τ
      intro j hj1 hj2
      dsimp only
      rw [hπ0, hπ_eq, hπ_eq]
      have hf1 : f ⟨j, by omega⟩ = rFun ⟨j - 2, by omega⟩ := by
        have h0 : j ≠ 0 := by omega
        have h1 : j ≠ 1 := by omega
        have h2 : j < τ := by omega
        simp [f, h0, h1, h2]
      have hf2 : f ⟨j + 1, by omega⟩ = rFun ⟨j + 1 - 2, by omega⟩ := by
        have hj0 : j ≠ 0 := by omega
        have h2 : j + 1 < τ := by omega
        simp [f, hj0, h2]
      rw [hf1, hf2, hrFun_w, hrFun_w]
      exact Rord.strictMono (by show (j - 2 : ℕ) < j + 1 - 2; omega)
    · -- (SB4): d(0, j) < d(0, j+1) for τ ≤ j, j + 1 < n
      intro j hj1 hj2
      dsimp only
      rw [hπ0, hπ_eq, hπ_eq]
      have hf1 : f ⟨j, by omega⟩ = oFun ⟨j - τ, by omega⟩ := by
        have h0 : j ≠ 0 := by omega
        have h1 : j ≠ 1 := by omega
        have h2 : ¬ j < τ := by omega
        simp [f, h0, h1, h2]
      have hf2 : f ⟨j + 1, by omega⟩ = oFun ⟨j + 1 - τ, by omega⟩ := by
        have hj0 : j ≠ 0 := by omega
        have h2 : ¬ j + 1 < τ := by omega
        simp [f, hj0, h2]
      rw [hf1, hf2, hoFun_w, hoFun_w]
      exact Oord.strictMono (by show (j - τ : ℕ) < j + 1 - τ; omega)
    · -- (SB5): d(0, 2) < d(1, j) for 2 ≤ j < τ
      intro j hj1 hj2
      dsimp only
      rw [hπ0, hπ1, hπ_eq, hπ_eq]
      have hf2 : f ⟨2, by omega⟩ = rFun ⟨0, by omega⟩ := by
        have h2 : 2 < τ := by omega
        simp [f, h2]
      have hfj : f ⟨j, by omega⟩ = rFun ⟨j - 2, by omega⟩ := by
        have h0 : j ≠ 0 := by omega
        have h1 : j ≠ 1 := by omega
        have h2 : j < τ := by omega
        simp [f, h0, h1, h2]
      rw [hf2, hfj]
      -- w u0 (rFun 0) = min_{r ∈ R} w u0 r ≤ w aMin rMin ≤ w u1 (rFun (j - 2))!
      have hrMin_R : rMin ∈ R := (Finset.mem_product.mp hmin_mem).2
      have h0_le_rMin : w u0 (rFun ⟨0, by omega⟩) ≤ w u0 rMin := by
        rw [hrFun_w]
        have hrMin_img : w u0 rMin ∈ Rimg := Finset.mem_image.mpr ⟨rMin, hrMin_R, rfl⟩
        have hmem_idx : ∃ idx : Fin (τ - 2), Rord idx = w u0 rMin := by
          have hrng : Set.range Rord = (Rimg : Set ℕ) := Finset.range_orderEmbOfFin Rimg hRimg_card
          have : w u0 rMin ∈ Set.range Rord := by rw [hrng]; exact hrMin_img
          exact this
        rcases hmem_idx with ⟨idx, hidx⟩
        rw [← hidx]
        exact Rord.monotone (show (⟨0, by omega⟩ : Fin (τ - 2)) ≤ idx from Nat.zero_le _)
      have hrMin_le_u1j : w aMin rMin ≤ w u1 (rFun ⟨j - 2, by omega⟩) := by
        apply hmin_le (u1, rFun ⟨j - 2, by omega⟩)
        refine Finset.mem_product.mpr ⟨?_, hrFun_mem _⟩
        rw [← hu01_set]; simp
      have hle : w u0 (rFun ⟨0, by omega⟩) ≤ w u1 (rFun ⟨j - 2, by omega⟩) := by
        have hstep : w u0 rMin ≤ w u1 (rFun ⟨j - 2, by omega⟩) := by
          simpa [hu0_eq] using hrMin_le_u1j
        exact le_trans h0_le_rMin hstep
      have hne_w : w u0 (rFun ⟨0, by omega⟩) ≠ w u1 (rFun ⟨j - 2, by omega⟩) := by
        apply hw_ne_of_ne_set u0 (rFun ⟨0, by omega⟩) u1 (rFun ⟨j - 2, by omega⟩)
          (hr_ne_u0 _).symm (hr_ne_u1 _).symm
        intro hset
        have hu0_in : u0 ∈ ({u1, rFun ⟨j - 2, by omega⟩} : Finset (Fin n)) := hset ▸ (by simp)
        rcases Finset.mem_insert.mp hu0_in with h | h
        · exact hu01_ne h
        · exact (hr_ne_u0 _).symm (Finset.mem_singleton.mp h)
      exact lt_of_le_of_ne hle hne_w


/-- **Exact-Size Coalition Reduction:** For any `τ`, a strictly deviating coalition `S`
of size `|S| ≥ τ` exists if and only if a strictly deviating coalition `T` of size `|T| = τ`
exists (by monotonicity of `max` on subsets). -/
theorem exists_dev_ge_iff_eq {n k τ : ℕ} (d : Fin n → Fin n → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (c : Fin n → Fin k) :
    (∃ S : Finset (Fin n), τ ≤ S.card ∧
      ∀ i (hi : i ∈ S), α * maxLoss d i S hi < maxLoss d i (clusterOf c i) (mem_clusterOf c i)) ↔
    (∃ T : Finset (Fin n), T.card = τ ∧
      ∀ i (hi : i ∈ T), α * maxLoss d i T hi < maxLoss d i (clusterOf c i) (mem_clusterOf c i)) := by
  constructor
  · rintro ⟨S, hcard, hstrict⟩
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨T, hTcard, fun i hiT => ?_⟩
    have hiS : i ∈ S := hTS hiT
    have hmono : maxLoss d i T hiT ≤ maxLoss d i S hiS := by
      rw [maxLoss_le_iff]
      intro j hjT
      exact le_maxLoss d i hiS (hTS hjT)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmono hα) (hstrict i hiS)
  · rintro ⟨T, hTcard, hstrict⟩
    exact ⟨T, le_of_eq hTcard.symm, hstrict⟩

end MaxLossCore
