import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.EarlierColouring
universe u v
variable {V K : Type u}

/-- Greedy colouring along an arbitrary well-founded orientation. Only earlier
neighbours, rather than the entire earlier segment, must have small cardinality. -/
theorem greedy (G : SimpleGraph V) (r : V → V → Prop) (wf : WellFounded r)
    (orient : ∀ x y, G.Adj x y → r x y ∨ r y x)
    (small : ∀ x, Cardinal.mk {y : V // r y x ∧ G.Adj y x} < Cardinal.mk K) :
    Nonempty (G.Coloring K) := by
  classical
  let earlier (x : V) := {y : V // r y x ∧ G.Adj y x}
  have available (x : V) (hist : ∀ y : V, r y x → K) :
      ∃ k : K, ∀ y : earlier x, k ≠ hist y.val y.property.1 := by
    by_contra! every
    let f (y : earlier x) := hist y.val y.property.1
    have surj : Function.Surjective f := by
      intro k
      obtain ⟨y,hy⟩ := every k
      exact ⟨y,hy.symm⟩
    exact (small x).not_ge (Cardinal.mk_le_of_surjective surj)
  let move (x : V) (hist : ∀ y : V, r y x → K) := (available x hist).choose
  let paint := wf.fix move
  have avoids (x y : V) (h : r x y) (xy : G.Adj x y) : paint y ≠ paint x := by
    have away := (available y (fun z _ => paint z)).choose_spec (⟨x,h,xy⟩ : earlier y)
    have eq : paint y = move y (fun z _ => paint z) := wf.fix_eq move y
    exact eq ▸ away
  refine ⟨⟨paint, ?_⟩⟩
  intro x y xy
  rcases orient x y xy with h | h
  · exact (avoids x y h xy).symm
  · exact avoids y x h xy.symm

/-- Countable backward degree gives an actual colouring by the first
uncountable initial ordinal, even if a level has arbitrarily large cardinality. -/
theorem aleph_one_of_countable_earlier {L : Type v} [LinearOrder L] [WellFoundedLT L]
    (G : SimpleGraph V) (level : V → L)
    (different : ∀ x y, G.Adj x y → level x ≠ level y)
    (count : ∀ x, Countable {y : V // level y < level x ∧ G.Adj y x}) :
    Nonempty (G.Coloring (Order.succ Cardinal.aleph0.{u}).ord.ToType) := by
  apply greedy G (fun x y => level x < level y) (InvImage.wf level wellFounded_lt)
  · intro x y xy
    exact lt_or_gt_of_ne (different x y xy)
  · intro x
    let : Countable {y : V // level y < level x ∧ G.Adj y x} := count x
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    have le : Cardinal.mk {y : V // level y < level x ∧ G.Adj y x} ≤ Cardinal.aleph0 := by
      simp
    exact le.trans_lt (Order.lt_succ _)

end W868.EarlierColouring
#print axioms W868.EarlierColouring.greedy
#print axioms W868.EarlierColouring.aleph_one_of_countable_earlier
