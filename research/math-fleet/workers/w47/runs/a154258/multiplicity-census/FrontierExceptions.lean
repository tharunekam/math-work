module
public import MultiplicityFrontier

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem fail4 {k : Nat} (h : 0 < k) : ¬ HasWitnesses k 4 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail6 {k : Nat} (h : 1 < k) : ¬ HasWitnesses k 6 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [3] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail11 {k : Nat} (h : 2 < k) : ¬ HasWitnesses k 11 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [5,7] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail60 {k : Nat} (h : 3 < k) : ¬ HasWitnesses k 60 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [17,43,53] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail420 {k : Nat} (h : 4 < k) : ¬ HasWitnesses k 420 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [107,251,353,409] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail52341 {k : Nat} (h : 5 < k) : ¬ HasWitnesses k 52341 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [44417,49261,51329,51899,52313] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail136931 {k : Nat} (h : 3 < k) : ¬ HasWitnesses k 136931 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [132749,133673,136841] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem fail850941 {k : Nat} (h : 5 < k) : ¬ HasWitnesses k 850941 :=
  fails_of_box (S:=31) (T:=17) (D:=1000) [336703,525209,533129,822259,846751] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.fail850941
