import CarrierLowerBounds
import CarrierPositiveTables

namespace Erdos132.EuclideanCarrier.ComplexModel

open Finset
open Erdos132.TriangularWordModels (Model)
open Erdos132.EuclideanCarrier.Positive (Placement rotate turn fitsInside covered identity emptyModel)
open scoped Classical

private noncomputable def unit : ℂ := coord (0,1)

private theorem unit_nonzero : unit≠0 := by
  intro h
  have hex : coord (0,1)=coord (0,0) := by simpa [unit,coord] using h
  have bad := congrArg Prod.snd (coord_injective hex)
  norm_num at bad

theorem turn_value (p : Point) : coord (turn p)=unit*coord p := by
  change coord (turn p)=coord (0,1)*coord p
  rw [←coord_multiply]
  apply congrArg coord
  apply Prod.ext <;> simp [turn,multiply]

theorem rotate_value (n : Nat) (p : Point) : coord (rotate n p)=unit^n*coord p := by
  induction n generalizing p with
  | zero => simp [rotate]
  | succ n ih =>
    rw [rotate,ih,turn_value,pow_succ]
    ring

theorem move_value (w : Placement) (p : Point) :
    coord (w.act p)=pose w.reflected (coord w.shift) (unit^w.turns) p := by
  change coord (plus w.shift (rotate w.turns (adjust w.reflected p)))=_
  rw [coord_plus,rotate_value,coord_adjust]
  rfl

theorem positive_member {bank : List Model} {host : List Point} {directions : List Placement} {mode : Bool}
    (ok : covered bank host directions mode=true) {m : Model} (mem : m∈bank) (requested : mode=true → m.rare=3) :
    Contains (sites host coord) m.points := by
  classical
  obtain ⟨j,val⟩ := List.get_of_mem mem
  have pick : bank.getD j.val emptyModel=m := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.isLt,Option.getD_some] using val
  let w := directions.getD j.val identity
  have fitted := Erdos132.EuclideanCarrier.Positive.placement ok j.isLt (pick.symm ▸ requested)
  refine ⟨w.reflected,coord w.shift,unit^w.turns,pow_ne_zero _ unit_nonzero,?_⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨w.act p,List.mem_toFinset.mpr (fitted p (pick.symm ▸ List.mem_toFinset.mp hp)),move_value _ _⟩

end Erdos132.EuclideanCarrier.ComplexModel
#print axioms Erdos132.EuclideanCarrier.ComplexModel.turn_value
#print axioms Erdos132.EuclideanCarrier.ComplexModel.move_value
#print axioms Erdos132.EuclideanCarrier.ComplexModel.positive_member
