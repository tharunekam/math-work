import FibonacciDeterminants

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ProgressionOccupancy

private theorem row_fib (n : ℕ) : row (n+1)=((Nat.fib n:ℤ),(Nat.fib (n+1):ℤ)) := by
  induction n using Nat.twoStepInduction
  · decide
  · decide
  · rename_i n a b
    change plus (row (n+1)) (row (n+2))=_
    rw [a,b]
    ext <;> simp [plus,Nat.fib_add_two]

private theorem row_fast (n : ℕ) : row n =
    if n=0 then (1,0) else ((Nat.fastFib (n-1):ℤ),(Nat.fastFib n:ℤ)) := by
  cases n with
  | zero => rfl
  | succ n => simp [row_fib,Nat.fastFib_eq]

def strideRow : ℕ → Point
  | 0 => (1,0)
  | 1 => (1,2)
  | 2 => (5,8)
  | 3 => (21,34)
  | 4 => (89,144)
  | 5 => (377,610)
  | 6 => (1597,2584)
  | 7 => (6765,10946)
  | 8 => (28657,46368)
  | 9 => (121393,196418)
  | 10 => (514229,832040)
  | 11 => (2178309,3524578)
  | 12 => (9227465,14930352)
  | 13 => (39088169,63245986)
  | 14 => (165580141,267914296)
  | 15 => (701408733,1134903170)
  | 16 => (2971215073,4807526976)
  | 17 => (12586269025,20365011074)
  | 18 => (53316291173,86267571272)
  | 19 => (225851433717,365435296162)
  | 20 => (956722026041,1548008755920)
  | 21 => (4052739537881,6557470319842)
  | 22 => (17167680177565,27777890035288)
  | 23 => (72723460248141,117669030460994)
  | _ => (0,0)

theorem stride_correct : ∀ i : Fin 24, strideRow i.val=row (3*i.val) := by
  simp_rw [row_fast]
  decide +kernel

def clearing : ℕ := 374215574699029336965830261321572395141120

def areaGcd (a b c d : Point) : ℕ :=
  Nat.gcd (triangle a b c).natAbs (Nat.gcd (triangle a b d).natAbs (triangle a c d).natAbs)

def checked (i j k l : ℕ) : Prop := i<j → j<k → k<l →
  areaGcd (strideRow i) (strideRow j) (strideRow k) (strideRow l) ∣ clearing

instance (i j k l : ℕ) : Decidable (checked i j k l) := by unfold checked; infer_instance

#print axioms stride_correct
end A154258.ProgressionOccupancy
