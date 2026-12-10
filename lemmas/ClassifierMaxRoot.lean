import Normal35

/-!
# Choosing and certifying a globally maximal root

The normal form and incidence predicates are from the W878 development,
adapted from Sean McLellan (Oceanswave). The finite maximum below changes
only the choice of root. A negative witness uses marked edges only.
-/

namespace Cage70.MaxRoot
open Finset Erdos64Cage35

abbrev Label := Fin 35
abbrev Rel := Label → Label → Bool

def relabel (R : Rel) (p l : Equiv.Perm Label) : Rel :=
  fun x z => R (p x) (l z)

/-- The score is maximal among all relabelings containing the fixed tree. -/
def IsMaximal (score : Rel → ℕ) (R : Rel) : Prop :=
  ∀ p l : Equiv.Perm Label, HasTree 35 (relabel R p l) →
    score (relabel R p l) ≤ score R

/-- Keep finite enumeration abstract so elaboration never unfolds a
concrete universe of pairs of permutations of 35 coordinates. -/
private theorem finite_max {α : Type} [Finite α] (P : α → Prop)
    (f : α → ℕ) (ne : ∃ a, P a) : ∃ a, P a ∧ ∀ t, P t → f t ≤ f a := by
  classical
  letI := Fintype.ofFinite α
  let S : Finset α := univ.filter P
  have hn : S.Nonempty := by
    obtain ⟨a, ha⟩ := ne
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image f hn
  exact ⟨a, (mem_filter.mp ha).2, fun t ht => hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

/-- Any score has a maximum on the nonempty finite set of normalized roots. -/
theorem exists_maximal_relabel (score : Rel → ℕ) {R : Rel}
    (h : ValidInc 35 R) :
    ∃ p l : Equiv.Perm Label,
      ValidInc 35 (relabel R p l) ∧
      HasTree 35 (relabel R p l) ∧
      IsMaximal score (relabel R p l) := by
  classical
  let eligible : Equiv.Perm Label × Equiv.Perm Label → Prop :=
    fun q => HasTree 35 (relabel R q.1 q.2)
  have ne : ∃ q, eligible q := by
    obtain ⟨p, l, _, ht, _, _⟩ := normalize35 h
    exact ⟨(p, l), ht⟩
  obtain ⟨q, hq, greatest⟩ := finite_max eligible
    (fun q => score (relabel R q.1 q.2)) ne
  refine ⟨q.1, q.2, h.perm q.1 q.2, hq, ?_⟩
  intro p l ht
  exact greatest (p.trans q.1, l.trans q.2) ht

/-- It suffices to classify the normalized roots maximizing any fixed score. -/
theorem supports_of_maximal {b c : Fin 3 → Vector Label 35}
    (score : Rel → ℕ)
    (classify : ∀ R : Rel, ValidInc 35 R → HasTree 35 R →
      IsMaximal score R → Supports b c R)
    {R : Rel} (h : ValidInc 35 R) : Supports b c R := by
  obtain ⟨p, l, hv, ht, hm⟩ := exists_maximal_relabel score h
  exact supports_of_relabel p l (classify _ hv ht hm)

/-- A score-preserving change of labels preserves maximality. -/
theorem maximal_relabel_of_score_eq {score : Rel → ℕ} {R : Rel}
    (hm : IsMaximal score R) (p l : Equiv.Perm Label)
    (same : score (relabel R p l) = score R) :
    IsMaximal score (relabel R p l) := by
  intro q r ht
  calc
    score (relabel (relabel R p l) q r) ≤ score R := hm (q.trans p) (r.trans l) ht
    _ = score (relabel R p l) := same.symm

def tailEdges (R : Rel) : ℕ :=
  (univ.filter (fun q : Fin 4 × Fin 4 => tailBlock R q.1 q.2 = true)).card

/-- Reordering only the four tail coordinates preserves the score. -/
theorem tailEdges_liftTail4 (R : Rel) (p l : Equiv.Perm (Fin 4)) :
    tailEdges (relabel R (liftTail4 p) (liftTail4 l)) = tailEdges R := by
  simp only [tailEdges, Finset.card_filter, relabel, tailBlock_relabel]
  exact Equiv.sum_comp (Equiv.prodCongr p l)
    (fun q : Fin 4 × Fin 4 => if tailBlock R q.1 q.2 = true then (1 : ℕ) else 0)

theorem maximal_liftTail4 {R : Rel} (hm : IsMaximal tailEdges R)
    (p l : Equiv.Perm (Fin 4)) :
    IsMaximal tailEdges (relabel R (liftTail4 p) (liftTail4 l)) :=
  maximal_relabel_of_score_eq hm _ _ (tailEdges_liftTail4 R p l)

theorem tailEdges_mono {P R : Rel}
    (sub : ∀ x z, P x z = true → R x z = true) :
    tailEdges P ≤ tailEdges R := by
  apply Finset.card_le_card
  intro q hq
  exact mem_filter.mpr ⟨mem_univ _,
    sub (excessIndex q.1) (excessIndex q.2) (mem_filter.mp hq).2⟩

/-- Only marked edges are needed to witness a larger normalized root. -/
theorem larger_marked_root_impossible {P R : Rel} {bound : ℕ}
    (sub : ∀ x z, P x z = true → R x z = true)
    (hm : IsMaximal tailEdges R) (current : tailEdges R ≤ bound)
    (p l : Equiv.Perm Label)
    (tree : HasTree 35 (relabel P p l))
    (larger : bound < tailEdges (relabel P p l)) : False := by
  have sub' : ∀ x z, relabel P p l x z = true → relabel R p l x z = true :=
    fun x z hxz => sub (p x) (l z) hxz
  have tree' : HasTree 35 (relabel R p l) :=
    fun x z hxz => sub' x z (tree x z hxz)
  have low := tailEdges_mono sub'
  have high := hm p l tree'
  omega

/-- Finite test for a proposed larger-root witness. -/
def checkLargerRoot (P : Rel) (bound : ℕ) (p l : Equiv.Perm Label) : Bool :=
  decide ((∀ x z : Label, treeEdge x.val z.val = true → P (p x) (l z) = true) ∧
    bound < tailEdges (relabel P p l))

theorem checkLargerRoot_sound {P R : Rel} {bound : ℕ}
    (sub : ∀ x z, P x z = true → R x z = true)
    (hm : IsMaximal tailEdges R) (current : tailEdges R ≤ bound)
    (p l : Equiv.Perm Label)
    (ok : checkLargerRoot P bound p l = true) : False := by
  have tested := of_decide_eq_true ok
  exact larger_marked_root_impossible sub hm current p l tested.1 tested.2

end Cage70.MaxRoot
#print axioms Cage70.MaxRoot.exists_maximal_relabel
#print axioms Cage70.MaxRoot.supports_of_maximal
#print axioms Cage70.MaxRoot.larger_marked_root_impossible
#print axioms Cage70.MaxRoot.checkLargerRoot_sound
