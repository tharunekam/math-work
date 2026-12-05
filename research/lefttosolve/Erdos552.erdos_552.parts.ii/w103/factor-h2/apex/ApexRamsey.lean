import ApexOrders
import RamseyWitness

/-! Two-colorings with no red four-cycle and no blue star on the extended
interval of regular graph orders about an odd prime square. -/
namespace Ramsey552.ApexRamsey
open EdgePentagons RegularOrders RamseyWitness

/-- The graph records the red edges. Its loopless complement gives the blue edges. -/
theorem at_order {p m k : Nat} (prime : TruncatedOrders.Prime p) (odd : p%2=1)
    (two : 2≤k) (even : k%2=0) (room : k<p)
    (low : (k+1)*p≤m+k) (high : m+k≤p*p+p) :
    ∃ g : Graph (Fin (m+k)), Degree g k ∧ ¬BlueStar g m := by
  obtain ⟨g,reg⟩ := ApexOrders.consecutive_orders prime odd two even room low high
  exact ⟨g,reg,excludes_blue_star reg⟩

/-- With red degree p−1 the leaf counts run from p²−p+1 through p²+1. -/
theorem prime_band {p m : Nat} (prime : TruncatedOrders.Prime p) (odd : p%2=1)
    (low : p*p-p+1≤m) (high : m≤p*p+1) :
    ∃ g : Graph (Fin (m+(p-1))), Degree g (p-1) ∧ ¬BlueStar g m := by
  have positive := prime.1
  have pred : p-1+1=p := by omega
  have square : p≤p*p := by
    simpa using Nat.mul_le_mul_left p (show 1≤p by omega)
  apply at_order (p:=p) prime odd (by omega) (by omega) (by omega)
  · rw [pred]
    omega
  · omega

/-- A coloring on 129 vertices avoiding a red quadrilateral and a blue
119-leaf star. The red graph is 10-regular. -/
theorem leaves_119 : ∃ g : Graph (Fin 129), Degree g 10 ∧ ¬BlueStar g 119 :=
  prime_band (p:=11) (m:=119) ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)

/-- Degree ten also gives a 144-vertex coloring avoiding a red quadrilateral
and a blue 134-leaf star. -/
theorem leaves_134 : ∃ g : Graph (Fin 144), Degree g 10 ∧ ¬BlueStar g 134 :=
  at_order (p:=13) (m:=134) (k:=10) ⟨by decide,by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The top of the p=11 band gives 132 vertices with no blue 122-leaf star. -/
theorem order_132 : ∃ g : Graph (Fin 132), Degree g 10 ∧ ¬BlueStar g 122 :=
  prime_band (p:=11) (m:=122) ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)

/-- The top of the p=13 band gives 182 vertices with no blue 170-leaf star. -/
theorem order_182 : ∃ g : Graph (Fin 182), Degree g 12 ∧ ¬BlueStar g 170 :=
  prime_band (p:=13) (m:=170) ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)

#print axioms at_order
#print axioms prime_band
#print axioms leaves_119
#print axioms leaves_134
#print axioms order_132
#print axioms order_182
end Ramsey552.ApexRamsey
