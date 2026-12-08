import lemmas.SunBaseNineForest
import lemmas.Channel3125Offsets

/-! The fixed 35-offset progression and the stationary modulus 121 are
coprime to every prime power on each moving row. -/
namespace SunBaseNineFixed

open SunBaseNineCover SunBaseNineForest SunBaseNineDisjoint PrimitiveSelector

private theorem blocker_trials : ∀ q ∈ blockers, 1 < q ∧ q < 900 ∧
    ∀ d : Fin 30, 2 ≤ d.val → d.val < q → ¬ d.val ∣ q := by decide

theorem blocker_prime {q : Nat} (hq : q ∈ blockers) : PrimeByDivisors q := by
  obtain ⟨large,bound,trials⟩ := blocker_trials q hq
  refine ⟨large, fun d hd => ?_⟩
  by_cases one : d = 1
  · exact Or.inl one
  by_cases full : d = q
  · exact Or.inr full
  obtain ⟨c,hc⟩ := hd
  have divides : c ∣ q := ⟨d, by rw [hc, Nat.mul_comm]⟩
  have dpos : 0 < d := by
    by_cases zero : d = 0
    · simp [zero] at hc; omega
    · omega
  have cpos : 0 < c := by
    by_cases zero : c = 0
    · simp [zero] at hc; omega
    · omega
  have done : c ≠ 1 := by intro x; simp [x] at hc; omega
  have smaller_d := Nat.le_of_dvd (by omega : 0 < q) (show d ∣ q from ⟨c,hc⟩)
  have smaller_c := Nat.le_of_dvd (by omega : 0 < q) divides
  have cne : c ≠ q := by
    intro ce
    have hh := Nat.mul_lt_mul_of_pos_right (by omega : 1 < d) cpos
    rw [Nat.one_mul, ← hc, ce] at hh
    omega
  by_cases small : d < 30
  · exact False.elim (trials ⟨d,small⟩ (by change 2 ≤ d; omega) (by change d < q; omega) ⟨c,hc⟩)
  · have sc : c < 30 := by
      by_cases big : 30 ≤ c
      · have lower := Nat.mul_le_mul (by omega : 30 ≤ d) big
        omega
      · omega
    exact False.elim (trials ⟨c,sc⟩ (by change 2 ≤ c; omega) (by change c < q; omega) divides)

private theorem different_coprime {p q : Nat} (hp : PrimeByDivisors p)
    (hq : PrimeByDivisors q) (ne : p ≠ q) : p.Coprime q := by
  rcases hp.2 (p.gcd q) (Nat.gcd_dvd_left p q) with one | full
  · exact one
  · rcases hq.2 p (full ▸ Nat.gcd_dvd_right p q) with h | h
    · have := hp.1
      omega
    · exact False.elim (ne h)

private theorem coprime_smaller {p a : Nat} (hp : PrimeByDivisors p) (ha : 0 < a)
    (small : a < p) : p.Coprime a := by
  rcases hp.2 (p.gcd a) (Nat.gcd_dvd_left p a) with one | full
  · exact one
  · have := Nat.le_of_dvd ha (Nat.gcd_dvd_right p a)
    omega

theorem fixed_factorization :
    SunChannel3125.M = (8*81)*(blockers.map (fun q => q^2)).prod := by decide

private theorem coprime_product {q : Nat} (xs : List Nat) (h : ∀ p ∈ xs, q.Coprime p) :
    q.Coprime xs.prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons a xs ih =>
    exact (h a (by simp)).mul_right (ih (fun p hp => h p (by simp [hp])))

/-- Coprimality with the exact progression modulus from the 35-offset source. -/
theorem vertex_coprime_fixed (r : Row) (hr : r ∈ rows) (i : Nat) :
    (vertex r hr i).Coprime SunChannel3125.M := by
  let p := vertex r hr i
  have prime := vertex_prime r hr i
  have seven : 7 ≤ p := by
    have h : ∀ s ∈ rows, 7 ≤ s.prime := by decide
    exact Nat.le_trans (h r hr) (SunBaseNine.seed_le (seed r hr) i)
  have co2 := coprime_smaller prime (by decide : 0 < 2) (show 2 < p by omega)
  have co3 := coprime_smaller prime (by decide : 0 < 3) (show 3 < p by omega)
  have co8 : p.Coprime 8 := co2.pow_right 3
  have co81 : p.Coprime 81 := co3.pow_right 4
  rw [fixed_factorization]
  apply (co8.mul_right co81).mul_right
  apply coprime_product
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  apply Nat.Coprime.pow_right
  apply different_coprime prime (blocker_prime hq)
  intro eq
  have mem : vertex r hr i ∈ blockers := by rwa [eq]
  exact avoids_blockers r hr i mem

private def eleven : Row := ⟨5,4,11⟩
private theorem eleven_listed : eleven ∈ rows := by decide

/-- Every chain except the stationary row at 11 avoids 11 at every depth. -/
theorem vertex_ne_eleven (r : Row) (hr : r ∈ rows) (active : r.prime ≠ 11) (i : Nat) :
    vertex r hr i ≠ 11 := by
  have ne : r ≠ eleven := fun eq => active (congrArg Row.prime eq)
  exact distinct_rows r eleven hr eleven_listed ne i 0

theorem vertex_coprime_121 (r : Row) (hr : r ∈ rows) (active : r.prime ≠ 11) (i : Nat) :
    (vertex r hr i).Coprime 121 := by
  have prime : PrimeByDivisors 11 := SunBaseNinePratt.source_prime_by_divisors eleven_listed
  exact (different_coprime (vertex_prime r hr i) prime (vertex_ne_eleven r hr active i)).pow_right 2

theorem fixed_coprime_121 : Nat.Coprime SunChannel3125.M 121 := by decide

#print axioms blocker_prime
#print axioms fixed_factorization
#print axioms vertex_coprime_fixed
#print axioms vertex_ne_eleven
#print axioms vertex_coprime_121
#print axioms fixed_coprime_121

end SunBaseNineFixed
