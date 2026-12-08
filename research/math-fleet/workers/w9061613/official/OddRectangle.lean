import OddException
import OrdinaryEdge
namespace PentominoPhysical
open OMA.S_oeis_a214294

/-- These three physical holes cannot be the entire defect on a 22×15
corner rectangle, even if every cell outside the rectangle is ignored. -/
theorem exceptional_rectangle {n : Nat} (large : 22≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F)
    (pattern : ∀ x<22, ∀ y<15, defect (n:=n) F (x,y) ↔ PentominoOddException.profile x y) : False := by
  obtain ⟨active,unique,_,holes⟩ := physical_sweep pack
  apply PentominoOddException.excluded (physicalFront active 15) (front_zero active)
  intro x hx
  have row : rowMask 15 x (defect (n:=n) F)=PentominoOddException.holes x := by
    apply Nat.eq_of_testBit_eq
    intro y
    by_cases hy : y<15
    · have eq : (rowMask 15 x (defect (n:=n) F)).testBit y=true ↔
          (PentominoOddException.holes x).testBit y=true := by
        rw [rowMask_bit,and_iff_right hy,PentominoOddException.mask_profile hx hy]
        exact pattern x hx y hy
      cases (rowMask 15 x (defect (n:=n) F)).testBit y <;>
        cases (PentominoOddException.holes x).testBit y <;> simp_all
    · have bit : (PentominoOddException.holes x).testBit y=false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (PentominoOddException.mask_bound x) (Nat.pow_le_pow_right (by decide) (by omega))
      classical
      simp [rowMask,PentominoSector18.Encode.gather_bit,hy,bit]
  rw [←row]
  apply physical_successor _ unique
  exact fun y hy => holes 15 x y (by omega) (by omega) hy

end PentominoPhysical
#print axioms PentominoPhysical.exceptional_rectangle
