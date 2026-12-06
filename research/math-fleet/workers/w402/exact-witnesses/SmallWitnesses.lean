import SimpleCycleSearch

namespace Erdos64.SmallWitness

def neighbors19 : Nat → List Nat
  | 0 => [1,2,3]
  | 1 => [0,4]
  | 2 => [0,5,6]
  | 3 => [0,7,8]
  | 4 => [1,9,10]
  | 5 => [2,7,11]
  | 6 => [2,8,14]
  | 7 => [3,5,8]
  | 8 => [3,6,7,14]
  | 9 => [4,10,18]
  | 10 => [4,9,16]
  | 11 => [5,12,13]
  | 12 => [11,13]
  | 13 => [11,12,18]
  | 14 => [6,8,15]
  | 15 => [14,16,17]
  | 16 => [10,15,17]
  | 17 => [15,16,18]
  | 18 => [9,13,17]
  | _ => []

theorem graph19_valid : ∀ u < 19, (neighbors19 u).Nodup ∧ u ∉ neighbors19 u ∧
    ∀ v ∈ neighbors19 u, v < 19 ∧ u ∈ neighbors19 v :=
  validGraph_sound neighbors19 19 (by decide +kernel)

theorem graph19_degree : ∀ v : Fin 19, 2 ≤ (neighbors19 v.val).length ∧
    ((neighbors19 v.val).length = 2 ↔ v.val = 1 ∨ v.val = 12) := by decide +kernel

set_option maxHeartbeats 0 in
theorem graph19_no_four_or_eight : ¬ HasSimpleCycle neighbors19 19 4 ∧ ¬ HasSimpleCycle neighbors19 19 8 := by
  have four : search neighbors19 19 3 = false := by decide +kernel
  have eight : search neighbors19 19 7 = false := by decide +kernel
  constructor
  · intro cycle
    exact (by decide : false ≠ true) (four.symm.trans ((search_iff neighbors19 19 3).mpr cycle))
  · intro cycle
    exact (by decide : false ≠ true) (eight.symm.trans ((search_iff neighbors19 19 7).mpr cycle))

theorem graph19_sixteen : HasSimpleCycle neighbors19 19 16 := by
  refine ⟨0, by decide, [1,4,9,10,16,15,17,18,13,11,5,2,6,8,3], by decide, ?_⟩
  exact (routeTest_iff neighbors19 0 0 [0] [1,4,9,10,16,15,17,18,13,11,5,2,6,8,3]).mp (by decide +kernel)

def neighbors20 : Nat → List Nat
  | 0 => [1,2,3]
  | 1 => [0,4]
  | 2 => [0,5,6]
  | 3 => [0,7,8]
  | 4 => [1,9,10]
  | 5 => [2,9]
  | 6 => [2,7,14]
  | 7 => [3,6,16]
  | 8 => [3,14,19]
  | 9 => [4,5,13]
  | 10 => [4,11,12]
  | 11 => [10,13,17]
  | 12 => [10,15,18]
  | 13 => [9,11,15]
  | 14 => [6,8,19]
  | 15 => [12,13,18]
  | 16 => [7,17,18]
  | 17 => [11,16,19]
  | 18 => [12,15,16]
  | 19 => [8,14,17]
  | _ => []

theorem graph20_valid : ∀ u < 20, (neighbors20 u).Nodup ∧ u ∉ neighbors20 u ∧
    ∀ v ∈ neighbors20 u, v < 20 ∧ u ∈ neighbors20 v :=
  validGraph_sound neighbors20 20 (by decide +kernel)

theorem graph20_degree : ∀ v : Fin 20, 2 ≤ (neighbors20 v.val).length ∧
    ((neighbors20 v.val).length = 2 ↔ v.val = 1 ∨ v.val = 5) := by decide +kernel

set_option maxHeartbeats 0 in
theorem graph20_no_four_or_eight : ¬ HasSimpleCycle neighbors20 20 4 ∧ ¬ HasSimpleCycle neighbors20 20 8 := by
  have four : search neighbors20 20 3 = false := by decide +kernel
  have eight : search neighbors20 20 7 = false := by decide +kernel
  constructor
  · intro cycle
    exact (by decide : false ≠ true) (four.symm.trans ((search_iff neighbors20 20 3).mpr cycle))
  · intro cycle
    exact (by decide : false ≠ true) (eight.symm.trans ((search_iff neighbors20 20 7).mpr cycle))

theorem graph20_sixteen : HasSimpleCycle neighbors20 20 16 := by
  refine ⟨0, by decide, [1,4,9,13,11,10,12,15,18,16,7,6,14,8,3], by decide, ?_⟩
  exact (routeTest_iff neighbors20 0 0 [0] [1,4,9,13,11,10,12,15,18,16,7,6,14,8,3]).mp (by decide +kernel)

def neighbors21 : Nat → List Nat
  | 0 => [1,2,3]
  | 1 => [0,4]
  | 2 => [0,5,6,11]
  | 3 => [0,7,8]
  | 4 => [1,9,10]
  | 5 => [2,11]
  | 6 => [2,7,12]
  | 7 => [3,6,15]
  | 8 => [3,12,13]
  | 9 => [4,16,18]
  | 10 => [4,11,20]
  | 11 => [2,5,10]
  | 12 => [6,8,13]
  | 13 => [8,12,14]
  | 14 => [13,15,16]
  | 15 => [7,14,17]
  | 16 => [9,14,20]
  | 17 => [15,18,19]
  | 18 => [9,17,19]
  | 19 => [17,18,20]
  | 20 => [10,16,19]
  | _ => []

theorem graph21_valid : ∀ u < 21, (neighbors21 u).Nodup ∧ u ∉ neighbors21 u ∧
    ∀ v ∈ neighbors21 u, v < 21 ∧ u ∈ neighbors21 v :=
  validGraph_sound neighbors21 21 (by decide +kernel)

theorem graph21_degree : ∀ v : Fin 21, 2 ≤ (neighbors21 v.val).length ∧
    ((neighbors21 v.val).length = 2 ↔ v.val = 1 ∨ v.val = 5) := by decide +kernel

set_option maxHeartbeats 0 in
theorem graph21_no_four_or_eight : ¬ HasSimpleCycle neighbors21 21 4 ∧ ¬ HasSimpleCycle neighbors21 21 8 := by
  have four : search neighbors21 21 3 = false := by decide +kernel
  have eight : search neighbors21 21 7 = false := by decide +kernel
  constructor
  · intro cycle
    exact (by decide : false ≠ true) (four.symm.trans ((search_iff neighbors21 21 3).mpr cycle))
  · intro cycle
    exact (by decide : false ≠ true) (eight.symm.trans ((search_iff neighbors21 21 7).mpr cycle))

theorem graph21_sixteen : HasSimpleCycle neighbors21 21 16 := by
  refine ⟨0, by decide, [1,4,9,16,14,15,17,19,20,10,11,2,6,7,3], by decide, ?_⟩
  exact (routeTest_iff neighbors21 0 0 [0] [1,4,9,16,14,15,17,19,20,10,11,2,6,7,3]).mp (by decide +kernel)

end Erdos64.SmallWitness
#print axioms Erdos64.SmallWitness.graph19_valid
#print axioms Erdos64.SmallWitness.graph19_degree
#print axioms Erdos64.SmallWitness.graph19_no_four_or_eight
#print axioms Erdos64.SmallWitness.graph19_sixteen
#print axioms Erdos64.SmallWitness.graph20_valid
#print axioms Erdos64.SmallWitness.graph20_degree
#print axioms Erdos64.SmallWitness.graph20_no_four_or_eight
#print axioms Erdos64.SmallWitness.graph20_sixteen
#print axioms Erdos64.SmallWitness.graph21_valid
#print axioms Erdos64.SmallWitness.graph21_degree
#print axioms Erdos64.SmallWitness.graph21_no_four_or_eight
#print axioms Erdos64.SmallWitness.graph21_sixteen
