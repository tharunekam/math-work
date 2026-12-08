import lemmas.PrimitiveNormCrt
import lemmas.PrimitiveLocalLift

namespace PrimitiveSelector

def baseEight : WeightedNormRow := ⟨8,1,6,1,2⟩
def baseNine : WeightedNormRow := ⟨9,1,1,1,0⟩
noncomputable def baseFive (k : Nat) : WeightedNormRow :=
  ⟨5^(2*k+1),1,25^k,(SunPrimitiveLocalLift.construction_at_five (k-1)).choose,0⟩

theorem baseEight_valid : baseEight.Valid := by
  change (8 : Int) ∣ 6-1*(9+1^2+2^2)
  decide
theorem baseNine_valid : baseNine.Valid := by
  change (9 : Int) ∣ 1-1*(9+1^2+0^2)
  decide

/-- The selected binary norm imposes exactly the digit 25^k at the next
power of five. The modulus, target, and weight are definitional. -/
theorem baseFive_valid {k : Nat} (hk : 0 < k) : (baseFive k).Valid := by
  let z := (SunPrimitiveLocalLift.construction_at_five (k-1)).choose
  have hr := (SunPrimitiveLocalLift.construction_at_five (k-1)).choose_spec.2
  change (9+z^2)%(5:Int)^(2*((k-1)+1)+1) =
    (25:Int)^((k-1)+1)%(5:Int)^(2*((k-1)+1)+1) at hr
  rw [show k-1+1=k by omega] at hr
  have hd := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr.symm)
  change ((5^(2*k+1):Nat):Int) ∣ ((25^k:Nat):Int) - 1*(9+z^2+0^2)
  have c5 : ((5 : Nat) : Int) = 5 := rfl
  have c25 : ((25 : Nat) : Int) = 25 := rfl
  simpa only [c5,c25,Int.natCast_pow, Int.one_mul, Int.zero_pow (by decide : 2 ≠ 0), Int.add_zero] using hd

#print axioms baseEight_valid
#print axioms baseNine_valid
#print axioms baseFive_valid

end PrimitiveSelector
