module

prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.ByCases

@[expose] public section
namespace A154258.MovingBoundary

theorem geometric_growth (f : Nat → Nat)
    (doubleStep : ∀ i, 2 * f i ≤ f (i + 2)) (i k : Nat) :
    2 ^ k * f i ≤ f (i + 2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := doubleStep (i+2*k)
    calc
      2^(k+1)*f i = 2*(2^k*f i) := by
        rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
      _ ≤ 2 * f (i+2*k) := Nat.mul_le_mul_left 2 ih
      _ ≤ f (i+2*(k+1)) := by
        rw [show i+2*(k+1)=i+2*k+2 by omega]
        exact step

theorem index_window (f : Nat → Nat)
    (mono : ∀ {i j}, i ≤ j → f i ≤ f j)
    (doubleStep : ∀ i, 2 * f i ≤ f (i+2))
    {lo hi i j k : Nat} (lower : lo ≤ f i) (upper : f j ≤ hi)
    (ratio : hi < 2^k*lo) : j < i+2*k := by
  apply Nat.lt_of_not_ge
  intro wide
  have g := geometric_growth f doubleStep i k
  have m := mono wide
  have h := Nat.mul_le_mul_left (2^k) lower
  omega

theorem fibonacci_double (f : Nat → Nat)
    (mono : ∀ {i j}, i ≤ j → f i ≤ f j)
    (rec : ∀ i, f (i+2) = f i + f (i+1)) (i : Nat) : 2*f i ≤ f (i+2) := by
  have h : f i ≤ f (i+1) := mono (Nat.le_succ i)
  rw [rec]
  omega

theorem squared_double (f : Nat → Nat)
    (doubleStep : ∀ i, 2*f i ≤ f (i+2)) (i : Nat) : 2*(f i)^2 ≤ (f (i+2))^2 := by
  have a := doubleStep i
  have b : f i ≤ f (i+2) := by omega
  have h := Nat.mul_le_mul a b
  simpa only [Nat.pow_two, Nat.mul_assoc] using h

theorem in_boundary_strip {X n p A B u v : Nat}
    (lower : X ≤ n) (upper : n ≤ 2*X) (witness : n=p+u+v)
    (near : A*n ≤ B*(n-p)) :
    (A*X ≤ 2*(B*u) ∧ u ≤ 2*X) ∨ (A*X ≤ 2*(B*v) ∧ v ≤ 2*X) := by
  have h := Nat.mul_le_mul_left A lower
  have sub : n-p = u+v := by omega
  rw [sub, Nat.mul_add] at near
  by_cases left : A*X ≤ 2*(B*u)
  · exact Or.inl ⟨left, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

end A154258.MovingBoundary

#print axioms A154258.MovingBoundary.geometric_growth
#print axioms A154258.MovingBoundary.index_window
#print axioms A154258.MovingBoundary.fibonacci_double
#print axioms A154258.MovingBoundary.squared_double
#print axioms A154258.MovingBoundary.in_boundary_strip
