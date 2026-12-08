import lemmas.BaseNineCover
import lemmas.PrimitiveInertFactor

/-! Separation of the dynamical primes in the base-nine covering of the
second-root-250 channel. The arguments apply to every choice of successors. -/
namespace SunBaseNineDisjoint

open SunBaseNineCover PrimitiveSelector

/-- The period of nine at a successor is its parent. -/
def ReturnsAt (p q : Nat) : Prop := ∀ d : Nat, 9^d % q = 1 ↔ p ∣ d

theorem unique_parent {p r q : Nat} (hp : ReturnsAt p q) (hr : ReturnsAt r q) :
    p = r :=
  Nat.dvd_antisymm ((hp r).mp ((hr r).mpr (Nat.dvd_refl r)))
    ((hr p).mp ((hp p).mpr (Nat.dvd_refl p)))

private theorem factor_4725 {p : Nat} (prime : PrimeByDivisors p) (large : 7 ≤ p)
    (hd : p ∣ 4725) : p = 7 := by
  have cop {a : Nat} (ha : 0 < a) (lt : a < p) : p.Coprime a := by
    rcases prime.2 (p.gcd a) (Nat.gcd_dvd_left p a) with one | full
    · exact one
    · have h := Nat.le_of_dvd ha (Nat.gcd_dvd_right p a)
      omega
  have h3 := cop (a := 3) (by decide) (by omega)
  have h5 := cop (a := 5) (by decide) (by omega)
  have h675 : p.Coprime (3*(3*(3*(5*5)))) :=
    Nat.coprime_mul_iff_right.mpr ⟨h3, Nat.coprime_mul_iff_right.mpr ⟨h3,
      Nat.coprime_mul_iff_right.mpr ⟨h3, Nat.coprime_mul_iff_right.mpr ⟨h5,h5⟩⟩⟩⟩
  have d7 := h675.dvd_of_dvd_mul_left (show p ∣ (3*(3*(3*(5*5))))*7 from hd)
  have := Nat.le_of_dvd (by decide : 0 < 7) d7
  omega

private theorem seven_is_not_a_period : ∀ r ∈ rows, 9^7 % r.prime ≠ 1 := by decide

/-- None of the 44 listed sources is an eligible successor of a prime ≥ 7. -/
theorem source_not_child (r : Row) (hr : r ∈ rows) {p : Nat}
    (prime : PrimeByDivisors p) (large : 7 ≤ p) (order : ReturnsAt p r.prime) : False := by
  obtain ⟨_, divides, _, _, _, hit, _⟩ := source_data r hr
  have hd := Nat.dvd_trans ((order r.period).mp hit) (Nat.dvd_of_mod_eq_zero divides)
  have eq := factor_4725 prime large hd
  subst p
  exact seven_is_not_a_period r hr ((order 7).mpr (Nat.dvd_refl 7))

/-- Distinct source primes have disjoint chains at arbitrary, independently
chosen depths, even when the prime-successor choices are nondeterministic. -/
theorem chains_disjoint (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows)
    (distinct : r.prime ≠ s.prime) (f g : Nat → Nat)
    (hf : f 0 = r.prime) (hg : g 0 = s.prime)
    (fp : ∀ i, PrimeByDivisors (f i)) (gp : ∀ j, PrimeByDivisors (g j))
    (fl : ∀ i, 7 ≤ f i) (gl : ∀ j, 7 ≤ g j)
    (fo : ∀ i, ReturnsAt (f i) (f (i+1))) (go : ∀ j, ReturnsAt (g j) (g (j+1)))
    (i j : Nat) : f i ≠ g j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rwa [hf, hg]
    | succ j =>
      intro h
      have edge := go j
      rw [← h, hf] at edge
      exact source_not_child _ hr (gp j) (gl j) edge
  | succ i ih =>
    cases j with
    | zero =>
      intro h
      have edge := fo i
      rw [h, hg] at edge
      exact source_not_child _ hs (fp i) (fl i) edge
    | succ j =>
      intro h
      have edge := fo i
      rw [h] at edge
      exact ih j (unique_parent edge (go j))

/-- Primes assigned to the 35 finite offsets in the small-offset certificate. -/
def blockers : List Nat :=
  [23,47,59,83,107,131,167,179,191,227,239,251,263,311,347,359,383,
   419,431,443,467,479,491,503,563,587,599,647,659,683,719,743,827,839,863]

set_option exponentiation.threshold 431 in
private theorem blocker_data : ∀ q ∈ blockers,
    2 < q ∧ 3^(2*(q/4)+1) % q = 1 ∧ (q-1)^2 % q = 1 := by decide

private theorem source_not_blocker : ∀ r ∈ rows, r.prime ∉ blockers := by decide

/-- A blocker never divides 3^p + 1, for any exponent p. -/
theorem blocker_avoids_plus_one {q : Nat} (mem : q ∈ blockers) (p : Nat) :
    ¬ q ∣ 3^p+1 := by
  obtain ⟨large, hthree, square⟩ := blocker_data q mem
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hm := Nat.mod_lt (3^p) (by omega : 0 < q)
  have hn : 3^p % q = q-1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hz
    have d := Nat.dvd_of_mod_eq_zero hz
    have hle := Nat.le_of_dvd (by omega : 0 < 3^p % q + 1) d
    omega
  have sq : (3^p)^2 % q = 1 := by rw [Nat.pow_mod, hn, square]
  have pos : (3^p)^(2*(q/4)+1) % q = 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm p, Nat.pow_mul, Nat.pow_mod, hthree,
      Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, sq,
    Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.one_mul, Nat.mod_mod, hn] at pos
  omega

/-- Every vertex of a chain from the cover avoids every finite-offset prime. -/
theorem chain_avoids_blockers (r : Row) (hr : r ∈ rows) (f : Nat → Nat)
    (start : f 0 = r.prime) (successor : ∀ i, f (i+1) ∣ 3^(f i)+1) (i : Nat) :
    f i ∉ blockers := by
  cases i with
  | zero => rw [start]; exact source_not_blocker r hr
  | succ i => exact fun h => blocker_avoids_plus_one h (f i) (successor i)

#print axioms unique_parent
#print axioms source_not_child
#print axioms chains_disjoint
#print axioms blocker_avoids_plus_one
#print axioms chain_avoids_blockers

end SunBaseNineDisjoint
