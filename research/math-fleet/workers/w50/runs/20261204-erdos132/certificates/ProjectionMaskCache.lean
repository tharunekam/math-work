module
public import ProjectionCovered
public section
namespace Erdos132.Coverage.ProjectionMaskCache
open Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProjectionCovered

theorem union_empty {α : Type} (region : α → Nat) :
    unionMask region [] = unionMask id [] := rfl

theorem union_cons {α : Type} {region : α → Nat} {a : α} {s : List α}
    {v : Nat} {vs : List Nat} (head : region a = v)
    (tail : unionMask region s = unionMask id vs) :
    unionMask region (a :: s) = unionMask id (v :: vs) := by
  change (region a ||| unionMask region s) = (v ||| unionMask id vs)
  rw [head, tail]

/-- Substitute a proof of the geometric union into its closed arithmetic coverage equation. -/
theorem cover {domain positive observed expected : Nat} (masks : observed = expected)
    (covered : domain &&& (positive ||| expected) = domain) :
    domain &&& (positive ||| observed) = domain := masks.symm ▸ covered

/-- A Boolean eligibility test that computes directly from a placed slot's digits. -/
@[expose] def applicableTo (signature : ProjectionGroup.Key)
    (layout : ProjectionRegions.Layout signature.k) (x : Nat) (c : Fin 4) : Bool :=
  if signature.pair=true then
    decide (c=layout.toRaw signature.shade) &&
    (List.finRange signature.k).all fun i =>
      decide (digit x (layout.position i).val = layout.toRaw (digit signature.first i.val))
  else true

@[expose] def applicable {pair : Bool} {parent : Nat} (x : Nat) (c : Fin 4)
    (s : Slot pair parent) : Bool :=
  applicableTo s.group.signature s.layout x c

theorem applicable_ready {pair : Bool} {parent : Nat} (x : Nat) (c : Fin 4)
    (s : Slot pair parent) (h : applicable x c s = true) : ready x c s = true := by
  apply decide_eq_true
  intro hp
  simp only [applicable, applicableTo, hp, ite_true, Bool.and_eq_true] at h
  exact ⟨fun i => of_decide_eq_true (List.all_eq_true.mp h.2 i (by simp)), of_decide_eq_true h.1⟩

theorem applicable_rows {pair : Bool} {parent : Nat} (x : Nat) (c : Fin 4)
    (ss : List (Slot pair parent)) (h : ss.all (applicable x c) = true) :
    ss.all (ready x c) = true :=
  List.all_eq_true.mpr fun s mem => applicable_ready x c s (List.all_eq_true.mp h s mem)

end Erdos132.Coverage.ProjectionMaskCache
#print axioms Erdos132.Coverage.ProjectionMaskCache.union_cons
#print axioms Erdos132.Coverage.ProjectionMaskCache.applicable_rows
