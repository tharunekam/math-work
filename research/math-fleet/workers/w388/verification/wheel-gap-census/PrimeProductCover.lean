prelude
import Init.Omega
import Init.Data.Nat.Coprime
import Init.Data.List.Nat.Prod
import Init.Data.List.Lemmas

namespace WheelPrimeProduct

def PrimeTrial (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬d ∣ p

private theorem divides_of_nonunit_prime {n p : Nat} (prime : PrimeTrial p)
    (nonunit : ¬n.Coprime p) : p ∣ n := by
  have pos : 0 < n.gcd p := Nat.gcd_pos_of_pos_right n (by have := prime.1; omega)
  have d : n.gcd p ∣ p := Nat.gcd_dvd_right n p
  have bound : n.gcd p ≤ p := Nat.le_of_dvd (by have := prime.1; omega) d
  have nontrivial : n.gcd p ≠ 1 := nonunit
  have eq : n.gcd p = p := by
    by_cases lt : n.gcd p < p
    · exact False.elim (prime.2 (n.gcd p) (by omega) lt d)
    · omega
  exact eq ▸ Nat.gcd_dvd_left n p

theorem prime_factor_of_nonunit {n : Nat} (ps : List Nat)
    (primes : ∀ p ∈ ps, PrimeTrial p) (nonunit : ¬n.Coprime ps.prod) :
    ∃ p ∈ ps, p ∣ n := by
  induction ps with
  | nil => exact False.elim (nonunit (Nat.coprime_one_right n))
  | cons p rest ih =>
    by_cases unit : n.Coprime p
    · have htail : ¬n.Coprime rest.prod := fun h => nonunit (Nat.coprime_mul_iff_right.mpr ⟨unit,h⟩)
      obtain ⟨d,hd,hn⟩ := ih (fun z hz => primes z (by simp [hz])) htail
      exact ⟨d, by simp [hd], hn⟩
    · exact ⟨p, by simp, divides_of_nonunit_prime (primes p (by simp)) unit⟩

private theorem member_dvd_product {p : Nat} (ps : List Nat) (hp : p ∈ ps) :
    p ∣ ps.prod := by
  induction ps with
  | nil => simp at hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst q
      exact Nat.dvd_mul_right p rest.prod
    · exact Nat.dvd_mul_left_of_dvd (ih h) q

/-- Every certified nonunit interval in a finite prime-product wheel gives
    a common covering residue c for all the primes. -/
theorem cover_from_nonunits (ps : List Nat) (x start width : Nat)
    (productPositive : 0 < ps.prod)
    (primes : ∀ p ∈ ps, p ≤ x ∧ PrimeTrial p)
    (interior : ∀ m, 1 ≤ m → m ≤ width → ¬(start+m).Coprime ps.prod) :
    ∃ c : Nat, width ≤ c ∧ ∀ m, 1 ≤ m → m ≤ width →
      ∃ p, p ≤ x ∧ PrimeTrial p ∧ p ∣ c-m := by
  let multiple := (start+width+1) * ps.prod
  have big : start+width+1 ≤ multiple := by
    have h := Nat.mul_le_mul_left (start+width+1) (show 1 ≤ ps.prod by omega)
    simpa [multiple] using h
  refine ⟨multiple-start, by omega, ?_⟩
  intro m hm hwidth
  obtain ⟨p,hp,hdiv⟩ := prime_factor_of_nonunit ps (fun p h => (primes p h).2)
    (interior m hm hwidth)
  have period := member_dvd_product ps hp
  have top : p ∣ multiple := Nat.dvd_mul_left_of_dvd period (start+width+1)
  have eq : multiple-start-m = multiple-(start+m) := by omega
  exact ⟨p, (primes p hp).1, (primes p hp).2, eq ▸ Nat.dvd_sub top hdiv⟩

#print axioms prime_factor_of_nonunit
#print axioms cover_from_nonunits

end WheelPrimeProduct
