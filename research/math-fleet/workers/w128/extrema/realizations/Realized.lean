import RealizedGroups
import ExtremaData

namespace FourTermInterval.Extrema

theorem all26_realized {m : Nat} (hm : m ∈ maxima26) :
    Free m.testBit 26 ∧ count m.testBit 0 26 = 15 ∧ mask m.testBit 0 26 = m :=
  realized (List.all_eq_true.mp (show maxima26.all (realizes 26 15) = true from realizedTable26) m hm)

theorem all32_realized {m : Nat} (hm : m ∈ maxima32) :
    Free m.testBit 32 ∧ count m.testBit 0 32 = 18 ∧ mask m.testBit 0 32 = m :=
  realized (List.all_eq_true.mp (show maxima32.all (realizes 32 18) = true from realizedTable32) m hm)

theorem distinct26 : maxima26.Nodup ∧ maxima26.length = 80 := by decide +kernel
theorem distinct32 : maxima32.Nodup ∧ maxima32.length = 121 := by decide +kernel

#print axioms all26_realized
#print axioms all32_realized
#print axioms distinct26
#print axioms distinct32

end FourTermInterval.Extrema
