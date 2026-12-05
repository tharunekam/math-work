prelude
import Init.Data.List.Nat.Sum
import Init.Omega
import Init.RCases

/-! A characteristic-two difference fibre partitions into translation pairs.
Given the exact pair counts at the outputs, this file proves an integral gap
in its second and third collision moments using only Lean's standard library. -/

namespace A401119.PairMomentGap

def mass (p : List Nat) : Nat := (p.map fun k => 2*k).sum
def square (p : List Nat) : Nat := (p.map fun k => (2*k)^2).sum
def cube (p : List Nat) : Nat := (p.map fun k => (2*k)^3).sum

/-- The binomial coefficients with lower indices two and three follow Pascal's
recurrence. They count unordered selections of distinct translation pairs. -/
def two : Nat → Nat
  | 0 => 0
  | k+1 => two k + k
def three : Nat → Nat
  | 0 => 0
  | k+1 => three k + two k

private theorem square_step (k : Nat) : (k+1)*(k+1)=k*k+2*k+1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem cube_step (k : Nat) :
    (k+1)*(k+1)*(k+1) = k*k*k + 3*(k*k)+3*k+1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem two_formula (k : Nat) : 2*two k+k=k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2*(two k + k) + (k+1)=(k+1)*(k+1)
    rw [square_step]
    omega

theorem three_formula_aux (k : Nat) :
    6*three k+3*(k*k) = k*k*k+2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 6*(three k+two k)+3*((k+1)*(k+1)) =
      (k+1)*(k+1)*(k+1)+2*(k+1)
    rw [cube_step, square_step]
    have := two_formula k
    omega

private theorem square_double (k : Nat) : (2*k)^2 = 4*(k*k) := by
  change 1*(2*k)*(2*k) = (2*2)*(k*k)
  rw [Nat.one_mul]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem cube_double (k : Nat) : (2*k)^3 = 8*(k*k*k) := by
  change 1*(2*k)*(2*k)*(2*k) = (2*2*2)*(k*k*k)
  rw [Nat.one_mul]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem three_formula (k : Nat) :
    (2*k)^3+8*(2*k) = 6*(2*k)^2 + 48*three k := by
  rw [square_double, cube_double]
  have := three_formula_aux k
  omega

private theorem positive_three (k : Nat) : 0 < three (k+1+1+1) := by
  change 0 < (three k + two k + two (k+1) + (two k + k + (k+1)))
  omega

theorem count_triples (p : List Nat) :
    cube p + 8*mass p = 6*square p + 48*(p.map three).sum := by
  induction p with
  | nil => rfl
  | cons k p ih =>
    simp only [cube, mass, square, List.map_cons, List.sum_cons] at *
    have := three_formula k
    omega

/-- Each unordered triple of distinct input pairs contributes 48 ordered
triples. The gap excludes spurious near-misses in integer moment computations. -/
private theorem local_gap (k : Nat) :
    (2*k)^3 + 8*(2*k) = 6*(2*k)^2 ∨
      6*(2*k)^2+48 ≤ (2*k)^3+8*(2*k) := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        right
        have := three_formula (k+1+1+1)
        have := positive_three k
        omega

theorem gap (p : List Nat) :
    cube p + 8*mass p = 6*square p ∨
      6*square p + 48 ≤ cube p+8*mass p := by
  induction p with
  | nil => decide
  | cons k p ih =>
    simp only [cube, mass, square, List.map_cons, List.sum_cons] at *
    rcases local_gap k with h | h <;> rcases ih with ih | ih <;> omega

theorem eq_iff (p : List Nat) :
    cube p + 8*mass p = 6*square p ↔ ∀ k ∈ p, k ≤ 2 := by
  induction p with
  | nil => simp [cube, mass, square]
  | cons k p ih =>
    change (2*k)^3 + cube p + 8*(2*k + mass p) =
      6*((2*k)^2 + square p) ↔ _
    rw [List.forall_mem_cons, ← ih]
    rcases k with _ | k
    · simp
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · omega
    · have hl : 6*(2*(k+1+1+1))^2 + 48 ≤ (2*(k+1+1+1))^3+8*(2*(k+1+1+1)) := by
        have := three_formula (k+1+1+1)
        have := positive_three k
        omega
      rcases gap p with ht | ht <;> omega

end A401119.PairMomentGap

#print axioms A401119.PairMomentGap.count_triples
#print axioms A401119.PairMomentGap.gap
#print axioms A401119.PairMomentGap.eq_iff
