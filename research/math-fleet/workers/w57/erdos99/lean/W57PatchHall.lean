import W57PatchFree
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.Patch

/-- Hall's condition with a slack d. A representative in a dummy slot is
discarded, so at most d indices remain unmatched. -/
private theorem hall_with_slack {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (N : ι → Finset α) (d : ℕ)
    (h : ∀ X : Finset ι, X.card ≤ (X.biUnion N).card + d) :
    ∃ U : Finset ι, ∃ g : ↥((Finset.univ : Finset ι) \ U) → α,
      U.card ≤ d ∧ Function.Injective g ∧ ∀ i, g i ∈ N i.val := by
  classical
  let P (i : ι) : Finset (α ⊕ Fin d) := (N i).disjSum Finset.univ
  have hall (X : Finset ι) : X.card ≤ (X.biUnion P).card := by
    by_cases hX : X.Nonempty
    · have hh : X.biUnion P = (X.biUnion N).disjSum (Finset.univ : Finset (Fin d)) := by
        ext y
        cases y with
        | inl a => simp [P]
        | inr k =>
          constructor
          · intro _
            exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ k)
          · intro _
            obtain ⟨i, hi⟩ := hX
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.inr_mem_disjSum.mpr (Finset.mem_univ k)⟩
      simpa only [hh, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] using h X
    · simp [Finset.not_nonempty_iff_eq_empty.mp hX]
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective P).mp hall
  let U := Finset.univ.filter (fun i : ι => ∃ k : Fin d, f i = Sum.inr k)
  let M := (Finset.univ : Finset ι) \ U
  have hu (u : ↥U) : ∃ k : Fin d, f u.val = Sum.inr k :=
    (Finset.mem_filter.mp u.property).2
  let dummy (u : ↥U) : Fin d := (hu u).choose
  have hd (u : ↥U) : f u.val = Sum.inr (dummy u) := (hu u).choose_spec
  have hd_inj : Function.Injective dummy := by
    intro i j he
    apply Subtype.ext
    apply hf
    rw [hd i, hd j, he]
  have hsmall : U.card ≤ d := by
    simpa using Fintype.card_le_of_injective dummy hd_inj
  have hm (i : ↥M) : ∃ a : α, f i.val = Sum.inl a ∧ a ∈ N i.val := by
    cases hval : f i.val with
    | inl a =>
      refine ⟨a, rfl, ?_⟩
      have ha : Sum.inl a ∈ P i.val := by simpa only [hval] using hfN i.val
      exact Finset.inl_mem_disjSum.mp ha
    | inr k =>
      have hi : i.val ∉ U := (Finset.mem_sdiff.mp i.property).2
      exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hval⟩⟩))
  let g (i : ↥M) : α := (hm i).choose
  have hg (i : ↥M) : f i.val = Sum.inl (g i) ∧ g i ∈ N i.val := (hm i).choose_spec
  refine ⟨U, g, hsmall, ?_, fun i => (hg i).2⟩
  intro i j he
  apply Subtype.ext
  apply hf
  rw [(hg i).1, (hg j).1, he]

/-- Each surviving candidate is assigned a distinct conflicting old site.
For a diameter cover H, at most |H|-1 candidates are discarded. The strict
cardinality form also covers small Q and a singleton H. -/
theorem diameter_cover_matching {A H Q : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun T : Finset ℝ² => diam (T : Set ℝ²))
      {T : Finset ℝ² | T.card = A.card ∧ Erdos99.HasMinDist1 T} A)
    (hH : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hQQ : ∀ p ∈ Q, ∀ q ∈ Q, dist p q < diam (A : Set ℝ²))
    (hSQ : ∀ p ∈ A \ H, ∀ q ∈ Q, dist p q < diam (A : Set ℝ²))
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 1 ≤ dist p q) :
    ∃ U : Finset ↥Q, ∃ g : ↥((Finset.univ : Finset ↥Q) \ U) → ℝ²,
      U.card ≤ H.card - 1 ∧
      Q.card < ((Finset.univ : Finset ↥Q) \ U).card + H.card ∧
      Function.Injective g ∧ ∀ i, g i ∈ A \ H ∧ dist (g i) i.val.val < 1 := by
  classical
  let S := A \ H
  let N (q : ↥Q) : Finset ℝ² := S.filter (fun p => dist p q.val < 1)
  have hSS (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ S) :
      dist p q < diam (A : Set ℝ²) := by
    obtain ⟨hpA, hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hqA, hqH⟩ := Finset.mem_sdiff.mp hq
    apply lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA)
    intro he
    exact (hcover p hpA q hqA he).elim hpH hqH
  have hbudget (X : Finset ↥Q) : X.card < (X.biUnion N).card + H.card := by
    let X' := X.image (fun q : ↥Q => q.val)
    have hX' : X' ⊆ Q := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    have hex := exchange_capacity (S := S) (Q := X') hA hmin Finset.sdiff_subset hSS
      (fun p hp q hq => hQQ p (hX' hp) q (hX' hq))
      (fun p hp q hq => hSQ p hp q (hX' hq))
      (fun p hp q hq => hsep p (hX' hp) q (hX' hq))
    have hcardX : X'.card = X.card :=
      Finset.card_image_of_injective X Subtype.val_injective
    rw [hcardX] at hex
    have hpart : X.biUnion N = S \ retained S X' := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, hq, he⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp he
        refine Finset.mem_sdiff.mpr ⟨hpS, fun hr => ?_⟩
        have hge : 1 ≤ dist p q.val :=
          (Finset.mem_filter.mp hr).2 q.val (Finset.mem_image_of_mem _ hq)
        exact (not_lt_of_ge hge) hlt
      · intro hp
        obtain ⟨hpS, hnr⟩ := Finset.mem_sdiff.mp hp
        have hbad : ¬ ∀ q ∈ X', 1 ≤ dist p q := fun hgood =>
          hnr (Finset.mem_filter.mpr ⟨hpS, hgood⟩)
        push_neg at hbad
        obtain ⟨q, hq, hlt⟩ := hbad
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hpS, hlt⟩⟩
    have hR : retained S X' ⊆ S := Finset.filter_subset _ _
    have hcount := Finset.card_sdiff_add_card_eq_card hR
    rw [← hpart] at hcount
    have htotal : S.card + H.card = A.card := Finset.card_sdiff_add_card_eq_card hH
    omega
  have hpos : 0 < H.card := by simpa using hbudget ∅
  obtain ⟨U, g, hU, hgi, hgN⟩ := hall_with_slack N (H.card-1) (by
    intro X
    have := hbudget X
    omega)
  have hc : ((Finset.univ : Finset ↥Q) \ U).card + U.card = Q.card := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  exact ⟨U, g, hU, by omega, hgi, fun i => Finset.mem_filter.mp (hgN i)⟩

end W57.Patch

#print axioms W57.Patch.diameter_cover_matching
