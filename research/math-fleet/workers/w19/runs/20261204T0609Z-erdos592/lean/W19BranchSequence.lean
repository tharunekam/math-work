/- SPDX-License-Identifier: Apache-2.0 -/
import W19EventualFans

/-! An actual increasing independent branch sequence with arbitrary finite
common-neighbor budgets for its ordered pairs. A distinct-representatives
lemma converts increasing budgets into a single injective choice. -/
namespace W19BranchSequence
open Ordinal Set W19OmegaRows W19CodegreeFans

theorem branches (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) (budget : ℕ → ℕ → ℕ) :
    ∃ b : ℕ → Carrier, StrictMono b ∧ (∀ i, b i ∈ S) ∧ (∀ i j, ¬g.Adj (b i) (b j)) ∧
      ∀ i j, i < j → Nonempty (Fin (budget i j+1) ↪ Common g S (b i) (b j)) := by
  classical
  obtain ⟨U,hUS,hU,fan⟩ := W19EventualFans.simultaneous g tri S hS noFull
  have : Nonempty U := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hU]; exact opow_ne_zero _ omega0_ne_zero)
  have : NoMaxOrder U := by
    apply isSuccPrelimit_type_lt_iff.mp
    rw [hU]
    exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit
  have next (j : ℕ) (old : ∀ i : ℕ, i < j → U) :
      ∃ y : U, ∀ i (h : i < j), old i h < y ∧
        Nonempty (Fin (budget i j+1) ↪ Common g S (old i h).val y.val) := by
    have get (i : Fin j) := fan (old i.val i.isLt).val (old i.val i.isLt).property
      (budget i.val j+1)
    choose z hz after using get
    let bounds (i : Fin j) : U := max (old i.val i.isLt) ⟨z i,hz i⟩
    obtain ⟨c,hc⟩ := (Set.finite_range bounds).bddAbove
    obtain ⟨y,hy⟩ := exists_gt c
    refine ⟨y,fun i hi => ?_⟩
    let p : Fin j := ⟨i,hi⟩
    have above : bounds p < y := (hc (Set.mem_range_self p)).trans_lt hy
    have left : old i hi < y := (le_max_left _ _).trans_lt above
    have right : (⟨z p,hz p⟩ : U) < y := (le_max_right _ _).trans_lt above
    exact ⟨left,(after p y.val y.property right).2⟩
  choose pick works using next
  let q : ℕ → U := Nat.lt_wfRel.wf.fix pick
  have pair (i j : ℕ) (h : i < j) : q i < q j ∧
      Nonempty (Fin (budget i j+1) ↪ Common g S (q i).val (q j).val) := by
    have e : q j = pick j (fun k _ => q k) := WellFounded.fix_eq _ _ j
    rw [e]
    exact works j (fun k _ => q k) i h
  have apart {i j : ℕ} (h : i < j) : ¬g.Adj (q i).val (q j).val := by
    obtain ⟨f⟩ := (pair i j h).2
    let z := f ⟨0,Nat.zero_lt_succ _⟩
    exact fun adj => g.isIndepSet_neighborSet_of_triangleFree tri z.val
      z.property.2.1.symm z.property.2.2 adj.ne adj
  refine ⟨fun i => (q i).val,fun _ _ h => (pair _ _ h).1,fun i => hUS (q i).property,?_,
    fun i j h => (pair i j h).2⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact apart h
  · exact g.loopless.irrefl _
  · exact fun adj => apart h adj.symm

/-- Each nth set offers n+1 different elements, so countable greedy
selection has a distinct representative for every set. -/
theorem representatives {V : Type*} (A : ℕ → Set V)
    (enough : ∀ n, Nonempty (Fin (n+1) ↪ A n)) :
    ∃ r : ℕ ↪ V, ∀ n, r n ∈ A n := by
  classical
  have fresh (n : ℕ) (old : ∀ i : ℕ, i<n → V) :
      ∃ x ∈ A n, ∀ i (h : i < n), x ≠ old i h := by
    obtain ⟨f⟩ := enough n
    by_contra! none
    have duplicate (t : Fin (n+1)) : ∃ j : Fin n, (f t).val = old j.val j.isLt := by
      obtain ⟨i,hi,eq⟩ := none (f t).val (f t).property
      exact ⟨⟨i,hi⟩,eq⟩
    choose hit eq using duplicate
    have inject : Function.Injective hit := by
      intro i j same
      apply f.injective
      apply Subtype.ext
      rw [eq i,eq j,same]
    have impossible := Fintype.card_le_of_injective hit inject
    simp at impossible
  choose pick mem unused using fresh
  let q : ℕ → V := Nat.lt_wfRel.wf.fix pick
  have eqPick (n : ℕ) : q n = pick n (fun i _ => q i) := WellFounded.fix_eq _ _ n
  have distinct {i j : ℕ} (h : i<j) : q j ≠ q i := by
    rw [eqPick j]
    exact unused j (fun t _ => q t) i h
  refine ⟨⟨q,?_⟩,fun n => ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct h eq.symm).elim
    · exact h
    · exact (distinct h eq).elim
  · change q n ∈ A n
    rw [eqPick n]
    exact mem n (fun t _ => q t)
end W19BranchSequence
