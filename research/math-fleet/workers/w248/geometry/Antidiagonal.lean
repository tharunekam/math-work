import ModularPower

namespace CayleyGrowth.Antidiagonal

open MO515077.ModularPower

def J : Matrix := ⟨0,1,1,0⟩
def D : Matrix := ⟨1,0,0,-1⟩
def C : Matrix := ⟨3,1,1,0⟩

def seq : Nat → Int
  | 0 => 0
  | 1 => 1
  | k+2 => 3*seq (k+1) + seq k

def cpow : Nat → Matrix
  | 0 => identity
  | k+1 => mul (cpow k) C

theorem square_is_B : mul C C = B := rfl

theorem entries (k : Nat) :
    cpow (k+1) = ⟨3*seq (k+1)+seq k,seq (k+1),seq (k+1),seq k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mul (cpow (k+1)) C = _
    rw [ih]
    simp only [mul,C,seq,Matrix.mk.injEq]
    omega

theorem parity_determinant (k : Nat) :
    det (cpow (k+k)) = 1 ∧ det (cpow (k+k+1)) = -1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : det (cpow ((k+1)+(k+1))) = 1 := by
      rw [show (k+1)+(k+1)=(k+k+1)+1 by omega,cpow,det_mul,ih.2]
      decide
    refine ⟨he, ?_⟩
    rw [cpow,det_mul,he]
    decide

/-- The multiplying scalar is a square root of minus one modulo the level. -/
theorem root_of_minus_one (k : Nat) :
    let n := seq (k+k+1)
    let u := seq (k+k)
    u*u + 1 = n*(n-3*u) := by
  dsimp
  have h := (parity_determinant k).2
  rw [entries (k+k)] at h
  simp only [det] at h
  grind

theorem antidiagonal_lift (k : Nat) :
    let n := seq (k+1)
    let u := seq k
    mul (cpow (k+1)) J = ⟨n,3*n+u,u,n⟩ := by
  rw [entries]
  simp only [mul,J,Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero]

theorem diagonal_lift (k : Nat) :
    let n := seq (k+1)
    let u := seq k
    mul (cpow (k+1)) D = ⟨3*n+u,-n,n,-u⟩ := by
  rw [entries]
  simp only [mul,D,Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero,Int.mul_neg,
    Int.neg_mul,Int.one_mul]

theorem seq_growth (k : Nat) : 0 ≤ seq k ∧ 3*seq k ≤ seq (k+1) ∧ 1 ≤ seq (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 ≤ seq (k+1) ∧ 3*seq (k+1) ≤ 3*seq (k+1)+seq k ∧
      1 ≤ 3*seq (k+1)+seq k
    omega

theorem trace_bound (k : Nat) :
    tr (cpow (k+1)) = 3*seq (k+1)+2*seq k ∧ tr (cpow (k+1)) < 4*seq (k+1) := by
  rw [entries]
  simp only [tr]
  have h := seq_growth k
  omega

end CayleyGrowth.Antidiagonal

#print axioms CayleyGrowth.Antidiagonal.entries
#print axioms CayleyGrowth.Antidiagonal.root_of_minus_one
#print axioms CayleyGrowth.Antidiagonal.antidiagonal_lift
#print axioms CayleyGrowth.Antidiagonal.diagonal_lift
#print axioms CayleyGrowth.Antidiagonal.trace_bound
