module
public import FiveColourRejection
public section
namespace Erdos132.RedMask
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.FiveColourRejection
structure Chart where
  frame : Entry
  red : Nat
  deriving Inhabited
@[expose] def outside (s : Chart) (i : Nat) : Bool := ((s.red/2^i)%2)==1
@[expose] def Good (s : Chart) (j : Id) : Prop :=
  Four s.frame j ∧ kept j=true ∧
  (∀ c : Fin 4, (hue s.frame c).val<4) ∧
  (∀ a : Fin 5, a≠4 → ∃ c : Fin 4, hue s.frame c=a) ∧
  (∀ v : Fin (s.frame.old+1), outside s v.val=false ↔
    ∃ a : Fin (sites j),token s.frame a.val=v)
instance (s : Chart) (j : Id) : Decidable (Good s j) := by unfold Good; infer_instance
@[expose] def agrees (s : Chart) : Bool :=
  if h : s.frame.source < 5525 then decide (Good s ⟨s.frame.source,h⟩) else false
theorem sound (s : Chart) (a : agrees s=true) :
    ∃ j : Id, j.val=s.frame.source ∧ Good s j := by
  unfold agrees at a
  split at a
  · exact ⟨_,rfl,of_decide_eq_true a⟩
  · contradiction
end Erdos132.RedMask
#print axioms Erdos132.RedMask.sound
