import Init

namespace Erdos132.HomogeneousWeights

def tuples : Nat → Nat → List (List Nat)
  | 0, d => if d=0 then [[]] else []
  | k+1, d => (List.range (d+1)).flatMap fun i =>
      (tuples k (d-i)).map fun tail => i::tail

theorem complete (xs : List Nat) : xs∈tuples xs.length xs.sum := by
  induction xs with
  | nil => decide
  | cons a t ih =>
    change a::t ∈ (List.range (a+t.sum+1)).flatMap (fun i =>
      (tuples t.length (a+t.sum-i)).map fun tail => i::tail)
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨t,?_,rfl⟩⟩
    simpa only [Nat.add_sub_cancel_left] using ih

def weight : List Nat → List Nat → Nat
  | c::w,n::e => c*n+weight w e
  | _,_ => 0

def weights : Nat → List Nat
  | 3 => [0,1,15,18,23]
  | 4 => [0,1,24,37,41]
  | _ => [0,1,16,66,72]

def separated (w : List Nat) (d : Nat) : Bool :=
  (tuples 5 d).all fun a => (tuples 5 d).all fun b =>
    decide (weight w a = weight w b → a=b)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem cubic : separated (weights 3) 3 = true := by decide +kernel
theorem quartic : separated (weights 4) 4 = true := by decide +kernel
theorem quintic : separated (weights 5) 5 = true := by decide +kernel

theorem distinct {d : Nat} (lo : 3≤d) (hi : d≤5) {a b : List Nat}
    (la : a.length=5) (lb : b.length=5) (da : a.sum=d) (db : b.sum=d)
    (e : weight (weights d) a=weight (weights d) b) : a=b := by
  have valid : separated (weights d) d=true := by
    have possibilities : d=3 ∨ d=4 ∨ d=5 := by omega
    rcases possibilities with h|h|h
    · subst d
      exact cubic
    · subst d
      exact quartic
    · subst d
      exact quintic
  have ma : a∈tuples 5 d := by simpa only [la,da] using complete a
  have mb : b∈tuples 5 d := by simpa only [lb,db] using complete b
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid a ma) b mb)) e

end Erdos132.HomogeneousWeights
#print axioms Erdos132.HomogeneousWeights.complete
#print axioms Erdos132.HomogeneousWeights.cubic
#print axioms Erdos132.HomogeneousWeights.quartic
#print axioms Erdos132.HomogeneousWeights.quintic
#print axioms Erdos132.HomogeneousWeights.distinct
