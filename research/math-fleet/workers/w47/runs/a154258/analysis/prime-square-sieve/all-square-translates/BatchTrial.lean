module
prelude
public import PrimeTrial
public import PrimeSquareGap

@[expose] public section
namespace SunA154258.BatchTrial

/-- Balanced product of the 2^k integers starting at s. -/
def interval (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => interval s k * interval (s+2^k) k

theorem factor (s k d : Nat) (lo : s≤d) (hi : d<s+2^k) : d∣interval s k := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have same : s=d := by omega
    exact same ▸ Nat.dvd_refl _
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    by_cases small : d<s+2^k
    · exact Nat.dvd_mul_right_of_dvd (ih s lo small) _
    · exact Nat.dvd_mul_left_of_dvd (ih (s+2^k) (by omega) (by omega)) _

/-- One modular inverse excludes a common divisor from a whole block. -/
theorem excludes (P s k inv : Nat) (unit : (interval s k * inv)%P=1)
    (d : Nat) (lo : s≤d) (hi : d<s+2^k) (hd : d∣P) : d=1 := by
  have first : d∣interval s k * inv := Nat.dvd_mul_right_of_dvd (factor s k d lo hi) _
  have second : d∣P*((interval s k*inv)/P) := Nat.dvd_mul_right_of_dvd hd _
  have one : d∣1 := by
    rw [← unit, Nat.mod_def]
    exact Nat.dvd_sub first second
  exact Nat.dvd_one.mp one

theorem prime_of_product {P p limit : Nat} (divides : p∣P) (lo : 1<p) (hi : p<limit*limit)
    (clean : ∀ d, 2≤d → d<limit → d∣P → d=1) : PrimeSquareGap.Prime p := by
  refine ⟨lo,?_⟩
  intro d dvd
  obtain ⟨b,eq⟩ := dvd
  have irreducible := PrimeTrial.irreducible_of_trial lo hi (fun c hc small eqzero => by
    have one := clean c hc small (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero eqzero) divides)
    omega) d b eq.symm
  rcases irreducible with one | one
  · exact Or.inl one
  · right
    simpa only [one, Nat.mul_one] using eq.symm

#print axioms factor
#print axioms excludes
#print axioms prime_of_product
end SunA154258.BatchTrial
