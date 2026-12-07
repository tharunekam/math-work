import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityOrder

open RegularFourteenEqualityTable

def offsets (a : Triple) := [gap a.1 a.2.1,gap a.1 a.2.2,gap a.2.1 a.2.2]
def tkey (i j k : Nat) := 2^i+2^j+2^k
def normal (a : Triple) := ((List.range 14).flatMap (fun t =>
  [tkey ((t+a.1)%14) ((t+a.2.1)%14) ((t+a.2.2)%14),
   tkey ((t+14-a.1)%14) ((t+14-a.2.1)%14) ((t+14-a.2.2)%14)])).foldl min 16384

def fits (a : Triple) (row : Triple × Nat) :=
  decide (row.2=normal a ∧ row.1∈triples) &&
    (offsets row.1).all (fun x => decide (x<7) && (offsets a).contains x)
def atRow (i : Fin 14) (j k : Fin 14) := decide (¬(i<j ∧ j<k)) ||
  (triples.zip keys).any (fits (i.val,j.val,k.val))
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rep_0 : ∀j k : Fin 14,atRow 0 j k=true := by decide +kernel
theorem rep_1 : ∀j k : Fin 14,atRow 1 j k=true := by decide +kernel
theorem rep_2 : ∀j k : Fin 14,atRow 2 j k=true := by decide +kernel
theorem rep_3 : ∀j k : Fin 14,atRow 3 j k=true := by decide +kernel
theorem rep_4 : ∀j k : Fin 14,atRow 4 j k=true := by decide +kernel
theorem rep_5 : ∀j k : Fin 14,atRow 5 j k=true := by decide +kernel
theorem rep_6 : ∀j k : Fin 14,atRow 6 j k=true := by decide +kernel
theorem rep_7 : ∀j k : Fin 14,atRow 7 j k=true := by decide +kernel
theorem rep_8 : ∀j k : Fin 14,atRow 8 j k=true := by decide +kernel
theorem rep_9 : ∀j k : Fin 14,atRow 9 j k=true := by decide +kernel
theorem rep_10 : ∀j k : Fin 14,atRow 10 j k=true := by decide +kernel
theorem rep_11 : ∀j k : Fin 14,atRow 11 j k=true := by decide +kernel
theorem rep_12 : ∀j k : Fin 14,atRow 12 j k=true := by decide +kernel
theorem rep_13 : ∀j k : Fin 14,atRow 13 j k=true := by decide +kernel

#print axioms rep_0
#print axioms rep_1
#print axioms rep_2
#print axioms rep_3
#print axioms rep_4
#print axioms rep_5
#print axioms rep_6
#print axioms rep_7
#print axioms rep_8
#print axioms rep_9
#print axioms rep_10
#print axioms rep_11
#print axioms rep_12
#print axioms rep_13

end Erdos132.RegularFourteenEqualityOrder
