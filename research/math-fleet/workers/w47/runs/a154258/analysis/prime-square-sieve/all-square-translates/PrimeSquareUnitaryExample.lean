module
prelude
public import PrimeSquareUnitary
public import BatchTrial

@[expose] public section
namespace SunA154258.PrimeSquareUnitaryExample

theorem prime_root : PrimeSquareGap.Prime 49061381 := by
  apply BatchTrial.prime_of_product (P:=49061381) (limit:=8194) (Nat.dvd_refl _) (by decide) (by decide)
  exact BatchTrial.excludes 49061381 2 13 41377499 (by decide +kernel)

theorem unitary_at_both_neighbors :
    49061381 % 7=5 ∧ 49061381^2-1=24*100292462734465 ∧
    49061381^2+1=26*92577657908737 ∧
    (100292462734465 : Nat).Coprime (6*24*26) ∧ (92577657908737 : Nat).Coprime (6*24*26) ∧
    100292462734465%(6*24*26)=1 ∧ 92577657908737%(6*24*26)=1 ∧
    5∣(100292462734465 : Nat) ∧ 53∣(92577657908737 : Nat) := by decide +kernel

#print axioms prime_root
#print axioms unitary_at_both_neighbors
end SunA154258.PrimeSquareUnitaryExample
