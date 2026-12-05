prelude
import Init.Omega
import Init.Data.List.Nat.Sum

namespace WheelMoment

def squares : List Nat → Nat
  | [] => 0
  | a :: s => a*a + squares s

def pairs : List Nat → Nat
  | [] => 0
  | a :: s => a*s.sum + pairs s

def adjacent : List Nat → Nat
  | [] => 0
  | a :: s => a*s.headD 0 + adjacent s

def distant : List Nat → Nat
  | [] => 0
  | a :: s => a*s.tail.sum + distant s

theorem head_tail_sum (s : List Nat) : s.sum = s.headD 0 + s.tail.sum := by
  cases s <;> simp

theorem square_expansion (s : List Nat) :
    s.sum*s.sum = squares s + 2*pairs s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.sum_cons, squares, pairs, Nat.add_mul, Nat.mul_add]
    rw [ih, Nat.mul_comm s.sum a]
    omega

theorem split_pairs (s : List Nat) : pairs s = adjacent s + distant s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h : a*s.sum = a*s.headD 0 + a*s.tail.sum := by
      calc
        a*s.sum = a*(s.headD 0 + s.tail.sum) := congrArg (a * ·) (head_tail_sum s)
        _ = _ := Nat.mul_add _ _ _
    change a*s.sum + pairs s = (a*s.headD 0 + adjacent s) + (a*s.tail.sum + distant s)
    rw [h,ih]
    omega

theorem partition_moment (blocks : List (List Nat)) :
    (blocks.map (fun s => s.sum*s.sum)).sum =
      (blocks.map squares).sum + 2*(blocks.map adjacent).sum + 2*(blocks.map distant).sum := by
  induction blocks with
  | nil => rfl
  | cons s r ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [square_expansion,split_pairs,ih]
    omega

theorem phase_moment_lower (blocks : List (List Nat)) (q S C : Nat)
    (copied : (blocks.map squares).sum = q*S) (boundaries : (blocks.map adjacent).sum = C) :
    q*S + 2*C ≤ (blocks.map (fun s => s.sum*s.sum)).sum := by
  rw [partition_moment,copied,boundaries]
  omega

end WheelMoment

#print axioms WheelMoment.head_tail_sum
#print axioms WheelMoment.square_expansion
#print axioms WheelMoment.split_pairs
#print axioms WheelMoment.partition_moment
#print axioms WheelMoment.phase_moment_lower
