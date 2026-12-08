import RegisteredSmallTen
import RegisteredTenZero
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions

private theorem remaining_side {n k : Nat} (large : 50≤n) (phase : n%6=0) (eq : 10+5*k=n^2) :
    n=60 ∨ (90≤n ∧ n%6=0) := by
  by_cases far : 90≤n
  · exact Or.inr ⟨far,phase⟩
  · left
    have small : n≤89 := by omega
    interval_cases n <;> norm_num at * <;> omega

theorem registered_ten_large : ∀ n≥50, ConstrainedExcluded n 10 := by
  intro n large
  by_cases phase : n%6=0
  · intro F pack total each tight
    have ar : (BoardHoles n F).card+5*F.card=n^2 := area pack
    rw [total] at ar
    exact registered_ten_zero (remaining_side large phase ar) F pack total each tight
  · exact ten_nonzero (by omega) phase

theorem registered_ten : ∀ n≥17, ConstrainedExcluded n 10 := by
  intro n lower
  by_cases large : 50≤n
  · exact registered_ten_large n large
  · intro F pack total each tight
    have ar : (BoardHoles n F).card+5*F.card=n^2 := area pack
    rw [total] at ar
    exact registered_small_ten n (ten_small_sides n F.card lower (by omega) ar) F pack total each tight

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.registered_ten_large
#print axioms PentominoPhysicalZones.registered_ten
