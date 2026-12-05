module
prelude
public import FrontierBackwardGreedy

@[expose] public section
namespace Erdos41.FrontierMultisetCount

/-- Increasing index tuples, with repetitions, on n positions. -/
def tuples : Nat → Nat → List (List Nat)
  | 0,_ => [[]]
  | k+1,n => (List.range n).flatMap (fun i => (tuples k (i+1)).map (fun l => l++[i]))

def count : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 0
  | k+1,n+1 => count (k+1) n+count k (n+1)

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

def rising : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,n => n*rising k (n+1)

private theorem endpoint (k n : Nat) : rising (k+1) n = rising k n*(n+k) := by
  induction k generalizing n with
  | zero => simp [rising]
  | succ k ih =>
    change n*rising (k+1) (n+1)=(n*rising k (n+1))*(n+(k+1))
    rw [ih,Nat.mul_assoc]
    have h : n+1+k=n+(k+1) := by omega
    rw [h]

theorem numerator (k n : Nat) : factorial k*count k n=rising k n := by
  induction k generalizing n with
  | zero => simp [factorial,count,rising]
  | succ k ih =>
    induction n with
    | zero => simp [count,rising]
    | succ n ihN =>
      have one : factorial (k+1)*count k (n+1)=(k+1)*rising k (n+1) := by
        rw [factorial,Nat.mul_assoc,ih]
      rw [count,Nat.mul_add,ihN,one,endpoint k (n+1)]
      change n*rising k (n+1)+(k+1)*rising k (n+1)=rising k (n+1)*(n+1+k)
      rw [←Nat.add_mul,Nat.mul_comm (rising k (n+1))]
      congr 1 <;> omega

theorem cardinal (k n : Nat) : (tuples k n).length=count k n := by
  induction k generalizing n with
  | zero => simp [tuples,count]
  | succ k ih =>
    induction n with
    | zero => simp [tuples,count]
    | succ n ihN =>
      rw [tuples,count]
      rw [List.range_succ,List.flatMap_append,List.length_append]
      change (tuples (k+1) n).length+((tuples k (n+1)).map (fun l => l++[n]) ++ []).length=_
      simp [ihN,ih]

theorem append_mem {k n last : Nat} {t : List Nat} (small : last<n)
    (previous : t∈tuples k (last+1)) : t++[last]∈tuples (k+1) n :=
  List.mem_flatMap.mpr ⟨last,List.mem_range.mpr small,List.mem_map.mpr ⟨t,previous,rfl⟩⟩

end Erdos41.FrontierMultisetCount
#print axioms Erdos41.FrontierMultisetCount.numerator
#print axioms Erdos41.FrontierMultisetCount.cardinal
#print axioms Erdos41.FrontierMultisetCount.append_mem

