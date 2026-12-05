module
public import Init
public import Init.Omega
public import Init.Grind.Ring.Field
public import Init.Grind.Ring.CommSolver
public import Init.Grind.Lemmas

@[expose] public section
namespace A401119.FoldedMersenne
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

def tag (x : K) : K := x^2+x

def partialTrace (z : K) : Nat → K
  | 0 => 0
  | k+1 => (partialTrace z k)^2+z

def derivative (k : Nat) (x : K) : K := (x+1)^(2^k-1)+x^(2^k-1)

theorem partialTrace_add (u v : K) (k : Nat) :
    partialTrace (u+v) k = partialTrace u k+partialTrace v k := by
  induction k with
  | zero => simp [partialTrace]; grind
  | succ k ih => simp only [partialTrace, ih]; grind

theorem partialTrace_tag (x : K) (k : Nat) :
    partialTrace (tag x) k = x^(2^k)+x := by
  induction k with
  | zero => simp [partialTrace, Semiring.pow_one]; grind
  | succ k ih => rw [partialTrace, ih, Nat.pow_succ, Nat.mul_two, Semiring.pow_add]; unfold tag; grind

private theorem frobenius_add_one (x : K) (k : Nat) : (x+1)^(2^k)=x^(2^k)+1 := by
  induction k with
  | zero => simp [Semiring.pow_one]
  | succ k ih => rw [Nat.pow_succ, Nat.mul_two, Semiring.pow_add, Semiring.pow_add, ih]; grind

omit [IsCharP K 2] in
private theorem previous_power (k : Nat) (z : K) : z^(2^k-1)*z = z^(2^k) := by
  rw [← Semiring.pow_succ]
  have hp := Nat.two_pow_pos k
  congr 1
  omega

theorem folded_identity (k : Nat) (x : K) :
    tag x * derivative k x = partialTrace (tag x) k := by
  have h1 := previous_power k (x+1)
  have hx := previous_power k x
  have hs := frobenius_add_one x k
  have ex1 := congrArg (fun v : K => x*v) h1
  have ex2 := congrArg (fun v : K => (x+1)*v) hx
  rw [partialTrace_tag]
  unfold tag derivative
  grind

theorem third_input (k : Nat) (x y b : K)
    (hx : derivative k x=b) (hy : derivative k y=b)
    (hxy : tag (x+y) ≠ 0) : derivative k (x+y)=b := by
  have h₁ := folded_identity k x
  have h₂ := folded_identity k y
  have h₃ := folded_identity k (x+y)
  have hs : tag (x+y)=tag x+tag y := by unfold tag; grind
  rw [hs,partialTrace_add] at h₃
  rw [hx] at h₁
  rw [hy] at h₂
  have hprod : tag (x+y)*(derivative k (x+y)-b)=0 := by rw [hs]; grind
  rcases Field.of_mul_eq_zero hprod with h | h
  · exact False.elim (hxy h)
  · grind

#print axioms folded_identity
#print axioms third_input
end A401119.FoldedMersenne
