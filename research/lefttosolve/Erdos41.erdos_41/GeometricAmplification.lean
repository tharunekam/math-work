module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.GeometricAmplification

private theorem bernoulli (u v : Nat) (uv : u<v) (n : Nat) :
    (u+n)*u^n ≤ u*v^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have powers := Nat.pow_le_pow_left (Nat.le_of_lt uv) n
    calc
      (u+(n+1))*u^(n+1) = ((u+n)*u^n)*u + u*(u^n) := by
        rw [Nat.pow_succ,←Nat.add_assoc,Nat.add_mul,Nat.one_mul]
        simp only [Nat.mul_left_comm,Nat.mul_comm]
      _ ≤ (u*v^n)*u + u*v^n := Nat.add_le_add (Nat.mul_le_mul_right u ih)
        (Nat.mul_le_mul_left u powers)
      _ = (u*v^n)*(u+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ (u*v^n)*v := Nat.mul_le_mul_left _ uv
      _ = u*v^(n+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

/-- An integral ratio strictly above one outgrows every constant even arbitrarily late. -/
theorem powers (u v C N : Nat) (pos : 0<u) (lt : u<v) :
    ∃ n, N≤n ∧ C*u^n < v^n := by
  let n := C*u+N+1
  refine ⟨n,by dsimp [n]; omega,?_⟩
  have b := bernoulli u v lt n
  have strict := Nat.mul_lt_mul_of_pos_right (show C*u < u+n by dsimp [n]; omega)
    (Nat.pow_pos pos : 0<u^n)
  cases Nat.lt_or_ge (C*u^n) (v^n) with
  | inl done => exact done
  | inr bad =>
    have opposite := Nat.mul_le_mul_left u bad
    have eq : (C*u)*u^n=u*(C*u^n) := by
      simp only [Nat.mul_comm,Nat.mul_assoc]
    rw [eq] at strict
    omega

/-- Products telescope along successive rational growth comparisons. -/
theorem iterate (g : Nat → Nat) (p q : Nat) (step : ∀ n,q*g (n+1)≤p*g n) (n : Nat) :
    q^n*g n ≤ p^n*g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      q^(n+1)*g (n+1) = q^n*(q*g (n+1)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ q^n*(p*g n) := Nat.mul_le_mul_left _ (step n)
      _ = p*(q^n*g n) := Nat.mul_left_comm _ _ _
      _ ≤ p*(p^n*g 0) := Nat.mul_le_mul_left _ ih
      _ = p^(n+1)*g 0 := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_comm,Nat.mul_assoc]

end Erdos41.GeometricAmplification
#print axioms Erdos41.GeometricAmplification.powers
#print axioms Erdos41.GeometricAmplification.iterate
