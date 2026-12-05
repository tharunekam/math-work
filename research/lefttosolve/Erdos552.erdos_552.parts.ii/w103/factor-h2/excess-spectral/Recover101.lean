import MaskCertificate
import CycleTransport

/-! The radius-22 circulant on 101 vertices determines ordinary cyclic
commutation for zero-one adjacency tables. -/
namespace Ramsey552.Recover101
open TernaryShifts MaskOperators

theorem wave (B : Table) (per : Period B) (hb : CycleTransport.Binary B)
    (sync : commutes initial B) : CycleTransport.ShiftComm B 1 := by
  have zero : commutes [] B := fun _ _=>rfl
  have eq := mix_comm per Mask101.coeffs initial [] sync zero
  rw [MaskCertificate.certificate] at eq
  intro x y
  have transfer := eq x y
  simp only [left,right,act,Int.add_zero] at transfer
  have lx := (per x y (-1)).1
  have ry := (per x y (-1)).2
  change B (x+100) y=B (x+(-1)) y at lx
  change B x (y+100)=B x (y+(-1)) at ry
  rw [lx,ry] at transfer
  simp only [Int.add_neg_eq_sub] at transfer
  rcases hb (x+1) y with a|a <;> rcases hb (x-1) y with b|b <;>
    rcases hb x (y+1) with c|c <;> rcases hb x (y-1) with d|d <;> omega

#print axioms wave
end Ramsey552.Recover101
