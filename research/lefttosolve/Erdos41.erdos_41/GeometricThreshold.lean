module
prelude
public import GeometricAmplification
public import Init.RCases

@[expose] public section
namespace Erdos41.GeometricThreshold
open GeometricAmplification

private theorem iterate_lower (g : Nat → Nat) (p q : Nat) (step : ∀n,p*g n≤q*g (n+1)) (n : Nat) :
    p^n*g 0 ≤ q^n*g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      p^(n+1)*g 0 = p*(p^n*g 0) := by rw [Nat.pow_succ]; simp only [Nat.mul_comm,Nat.mul_assoc]
      _ ≤ p*(q^n*g n) := Nat.mul_le_mul_left _ ih
      _ = q^n*(p*g n) := Nat.mul_left_comm _ _ _
      _ ≤ q^n*(q*g (n+1)) := Nat.mul_le_mul_left _ (step n)
      _ = q^(n+1)*g (n+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem slow (g : Nat → Nat) (B p q : Nat) (pos : 0<p) (lt : p<B*q)
    (step : ∀n,q*g (n+1)≤p*g n) (K N : Nat) : ∃ n,N≤n ∧ K*g n<B^n := by
  obtain ⟨n,late,sm⟩ := powers p (B*q) (K*g 0) N pos lt
  refine ⟨n,late,?_⟩
  have bound := iterate g p q step n
  have raw : q^n*(K*g n) < q^n*B^n := calc
    _ = K*(q^n*g n) := Nat.mul_left_comm _ _ _
    _ ≤ K*(p^n*g 0) := Nat.mul_le_mul_left _ bound
    _ = (K*g 0)*p^n := by simp only [Nat.mul_comm,Nat.mul_left_comm]
    _ < (B*q)^n := sm
    _ = q^n*B^n := by rw [Nat.mul_pow,Nat.mul_comm]
  apply Nat.lt_of_not_ge
  intro opposite
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ opposite)) raw

theorem fast (g : Nat → Nat) (B p q : Nat) (pos : 0<B*q) (lt : B*q<p) (start : 0<g 0)
    (step : ∀n,p*g n≤q*g (n+1)) (K N : Nat) : ∃ n,N≤n ∧ K*B^n<g n := by
  obtain ⟨n,late,large⟩ := powers (B*q) p K N pos lt
  refine ⟨n,late,?_⟩
  have bound := iterate_lower g p q step n
  have one := Nat.mul_le_mul_left (p^n) start
  rw [Nat.mul_one] at one
  have raw : q^n*(K*B^n)<q^n*g n := calc
    _ = K*(B*q)^n := by
      rw [Nat.mul_pow]
      simp only [Nat.mul_assoc,Nat.mul_comm]
    _ < p^n := large
    _ ≤ p^n*g 0 := one
    _ ≤ q^n*g n := bound
  apply Nat.lt_of_not_ge
  intro opposite
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ opposite)) raw

end Erdos41.GeometricThreshold
#print axioms Erdos41.GeometricThreshold.slow
#print axioms Erdos41.GeometricThreshold.fast
