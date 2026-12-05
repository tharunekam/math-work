module
public import MultiplicityFrontier
public import FrontierBoxes

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem fail4 {k : Nat} (h : 0 < k) : ¬ HasWitnesses k 4 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors4) [] (by decide +kernel)
    (by decide +kernel) box4 h

theorem fail6 {k : Nat} (h : 1 < k) : ¬ HasWitnesses k 6 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors6) [3] (by decide +kernel)
    (by decide +kernel) box6 h

theorem fail11 {k : Nat} (h : 2 < k) : ¬ HasWitnesses k 11 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors11) [5,7] (by decide +kernel)
    (by decide +kernel) box11 h

theorem fail60 {k : Nat} (h : 3 < k) : ¬ HasWitnesses k 60 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors60) [17,43,53] (by decide +kernel)
    (by decide +kernel) box60 h

theorem fail420 {k : Nat} (h : 4 < k) : ¬ HasWitnesses k 420 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors420) [107,251,353,409] (by decide +kernel)
    (by decide +kernel) box420 h

theorem fail52341 {k : Nat} (h : 5 < k) : ¬ HasWitnesses k 52341 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors52341) [44417,49261,51329,51899,52313] (by decide +kernel)
    (by decide +kernel) box52341 h

theorem fail136931 {k : Nat} (h : 3 < k) : ¬ HasWitnesses k 136931 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors136931) [132749,133673,136841] (by decide +kernel)
    (by decide +kernel) box136931 h

theorem fail850941 {k : Nat} (h : 5 < k) : ¬ HasWitnesses k 850941 :=
  fails_of_box (S:=31) (T:=17) (divisors:=divisors850941) [336703,525209,533129,822259,846751] (by decide +kernel)
    (by decide +kernel) box850941 h

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.fail850941
