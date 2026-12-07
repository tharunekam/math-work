import MathFleet.W406.RegisteredEndpoint

/-! Recover each registered transition without factoring the successor plus
one. The original W43/W36 search, W114 certificates and TheBarLab recurrence
have squarefree support of primes above three and only two copies of three. -/
open Finset
namespace MathFleet.W406.RegisteredEndpoint

/-- The exponent of two, computed by halving the input. -/
def twos (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then twos (n / 2) + 1 else 0
termination_by n
decreasing_by omega

private theorem twos_of_odd {u : ℕ} (odd : u % 2 = 1) : twos u = 0 := by
  rw [twos]
  split <;> omega

private theorem twos_double {u : ℕ} (pos : 0 < u) : twos (2*u) = twos u + 1 := by
  rw [twos]
  split
  · have half : 2*u/2 = u := by omega
    rw [half]
  · omega

theorem twos_pow_mul (k u : ℕ) (odd : u % 2 = 1) : twos (2^k*u) = k := by
  induction k with
  | zero => simpa using twos_of_odd odd
  | succ k ih =>
    have pos : 0 < 2^k*u := Nat.mul_pos
      (Nat.pos_of_ne_zero (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))) (by omega)
    calc
      twos (2^(k+1)*u) = twos (2*(2^k*u)) := by rw [pow_succ]; congr 1; ac_rfl
      _ = twos (2^k*u)+1 := twos_double pos
      _ = k+1 := congrArg (·+1) ih

def threes (p : ℕ) : ℕ := if p%9 = 8 then 2 else if p%3 = 2 then 1 else 0

private theorem no_small_divisor {q : ℕ} {U : Finset ℕ} (prime : q.Prime) (small : q ≤ 3)
    (factors : ∀ r ∈ U, r.Prime ∧ 3 < r) : ¬ q ∣ ∏ r ∈ U, r := by
  intro dv
  obtain ⟨r, hr, divisor⟩ := (prime.prime.dvd_finsetProd_iff (S := U) (fun n : ℕ => n)).mp dv
  have same := (Nat.prime_dvd_prime_iff_eq prime (factors r hr).1).mp divisor
  have bound := (factors r hr).2
  omega

theorem scalar_decode {p k j : ℕ} {U : Finset ℕ} (hj : j ≤ 2)
    (factors : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (equation : 2^k * 3^j * (∏ r ∈ U,r) = p+1) :
    twos (p+1) = k ∧ threes p = j ∧ p%27 ≠ 26 := by
  let a := ∏ r ∈ U,r
  have nod2 : ¬ 2 ∣ 3^j*a := by
    intro dv
    rcases Nat.prime_two.dvd_mul.mp dv with h | h
    · exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
    · exact no_small_divisor Nat.prime_two (by decide) factors h
  have odd : (3^j*a)%2 = 1 := by
    by_contra bad
    exact nod2 (Nat.dvd_of_mod_eq_zero (by omega))
  have first : twos (p+1) = k := by
    rw [← equation, Nat.mul_assoc]
    exact twos_pow_mul k _ odd
  refine ⟨first, ?_⟩
  let b := 2^k * a
  have nb : ¬ 3 ∣ b := by
    intro dv
    rcases Nat.prime_three.dvd_mul.mp dv with h | h
    · exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact no_small_divisor Nat.prime_three (by decide) factors h
  have nonzero : b%3 ≠ 0 := fun h => nb (Nat.dvd_of_mod_eq_zero h)
  have scaled : 3^j * b = p+1 := by
    calc
      _ = 2^k*3^j*a := by dsimp only [b]; ac_rfl
      _ = _ := equation
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
    norm_num at scaled <;> unfold threes <;> split <;> (try split) <;> omega

theorem support_decode {X U : Finset ℕ} {p k j : ℕ} (sub : U ⊆ X)
    (factors : ∀ r ∈ X, r.Prime ∧ 3 < r)
    (equation : 2^k * 3^j * (∏ r ∈ U,r) = p+1) :
    X.filter (fun r => (p+1)%r = 0) = U := by
  ext r
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨member, divides⟩
    have prime := (factors r member).1
    have large := (factors r member).2
    have dv := Nat.dvd_of_mod_eq_zero divides
    rw [← equation] at dv
    rcases prime.dvd_mul.mp dv with powers | product
    · rcases prime.dvd_mul.mp powers with h | h
      · have lower := Nat.le_of_dvd (by decide : 0 < 2) (prime.dvd_of_dvd_pow h)
        omega
      · have lower := Nat.le_of_dvd (by decide : 0 < 3) (prime.dvd_of_dvd_pow h)
        omega
    · obtain ⟨q, hq, divisor⟩ := (prime.prime.dvd_finsetProd_iff (S := U) (fun n : ℕ => n)).mp product
      have same : r = q := (Nat.prime_dvd_prime_iff_eq prime (factors q (sub hq)).1).mp divisor
      exact same.symm ▸ hq
  · intro member
    refine ⟨sub member, Nat.mod_eq_zero_of_dvd ?_⟩
    rw [← equation]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun n : ℕ => n) member) _

def evaluateFast : List ℕ → Position
  | [] => start
  | p :: ps =>
    let s := evaluateFast ps
    next s p (twos (p+1)) (threes p) (s.support.filter (fun r => (p+1)%r = 0))

theorem Run.fast_evaluates {s : Position} {ps : List ℕ} (h : Run s ps) : evaluateFast ps = s := by
  induction h with
  | root => rfl
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    obtain ⟨two, three, _⟩ := scalar_decode (available.trans prefix.threes_le_two)
      (fun r hr => prefix.support_factors r (sub hr)) factor
    have used := support_decode sub prefix.support_factors factor
    simp only [evaluateFast, ih, two, three, used]

theorem Run.no_twenty_six {s : Position} {ps : List ℕ} (h : Run s ps) : ∀ p ∈ ps, p%27 ≠ 26 := by
  induction h with
  | root => simp
  | step prefix prime above fuel available sub factor ih =>
    intro p member
    rcases List.mem_cons.mp member with rfl | prior
    · exact (scalar_decode (available.trans prefix.threes_le_two)
        (fun r hr => prefix.support_factors r (sub hr)) factor).2.2
    · exact ih p prior

#print axioms scalar_decode
#print axioms support_decode
#print axioms Run.fast_evaluates
#print axioms Run.no_twenty_six
end MathFleet.W406.RegisteredEndpoint
