import Mathlib

/-!
Independent support note for W99's next-prime-11, 17-absent route.
Conditional on the forced 13,19 pair in ForcedSuppliers.lean (whose official
helper replay must be checked separately), peel all five small primes.
The seed-floor reduction is by @alanaut24; the residual-weight argument
is by @PianothShaveck (PR 40581). The finite route follows the W43
certificate and earlier credited checkers. This is a research helper,
not a proof of the registered target.
-/
namespace MathFleet.W99.SupplierLedger

open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def stripped : Finset ℕ := {5,7,11,13,19}

/-- Cancel the five fixed prime factors without any approximation. -/
theorem peel_five {a : ℕ} {P : Finset ℕ}
    (hsmall : stripped ⊆ P)
    (E : (2^a+1)*256*(∏ p ∈ P, (p + 1)) = 2^(a+1)*243*(∏ p ∈ P,p)) :
    2^16*(2^a+1)*(∏ q ∈ P \ stripped, (q + 1)) =
      2^a*73359*(∏ q ∈ P \ stripped,q) := by
  let S := P \ stripped
  have hD1 : ∏ p ∈ stripped, (p+1) = 161280 := by
    dsimp [stripped]
    decide +kernel
  have hD2 : ∏ p ∈ stripped, p = 95095 := by
    dsimp [stripped]
    decide +kernel
  have hu : (∏ p ∈ P, (p + 1)) = 161280 * ∏ q ∈ S, (q + 1) := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hsmall]
    change (∏ q ∈ S, (q + 1)) * (∏ p ∈ stripped, (p + 1)) = _
    rw [hD1, Nat.mul_comm]
  have hv : (∏ p ∈ P, p) = 95095 * ∏ q ∈ S,q := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hsmall]
    change (∏ q ∈ S,q) * (∏ p ∈ stripped,p) = _
    rw [hD2, Nat.mul_comm]
  rw [hu,hv,pow_succ] at E
  change 2^16*(2^a+1)*(∏ q ∈ S, (q + 1)) =
    2^a*73359*(∏ q ∈ S,q)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 630)
  calc
    _ = (2^a+1)*256*(161280*∏ q ∈ S, (q + 1)) := by ring
    _ = 2^a*2*243*(95095*∏ q ∈ S,q) := E
    _ = _ := by ring

/-- An odd prime absent from both the residual coefficient and support
cannot occur in ANY residual successor. In particular, after 13 and 19
supply 7 and 5, no remaining successor can contain 5 or 7. -/
theorem forbid_successor {a l K c : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime)
    (E : 2^c*(2^a+1)*(∏ q ∈ S, (q + 1)) = 2^a*K*(∏ q ∈ S,q))
    (hl : l.Prime) (hl2 : l ≠ 2) (hlc : ¬ l ∣ K)
    (hlS : l ∉ S) {r : ℕ} (hr : r ∈ S) : ¬ l ∣ r+1 := by
  intro hd
  have hsprod : r+1 ∣ ∏ q ∈ S, (q + 1) := Finset.dvd_prod_of_mem (fun q => q+1) hr
  have hleft : l ∣ 2^c*(2^a+1)*(∏ q ∈ S, (q + 1)) :=
    dvd_mul_of_dvd_right (dvd_trans hd hsprod) _
  rw [E] at hleft
  rcases hl.dvd_mul.mp hleft with h | h
  · rcases hl.dvd_mul.mp h with h | h
    · have h2 : l ∣ 2 := hl.dvd_of_dvd_pow h
      exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2)
    · exact hlc h
  · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hl.prime _).mp h
    have he : l = q := (Nat.prime_dvd_prime_iff_eq hl (hs q hq)).mp hdiv
    exact hlS (he.symm ▸ hq)

/-- Generic finite certificate for a lower bound on a shared supplier.
The only enumerated object is the multiplier, not the large prime. -/
theorem lower_from_multiplier {d K r k : ℕ}
    (h : r+1 = d*k) (he : 2 ∣ k) (h5 : ¬ 5 ∣ k) (hp : r.Prime)
    (cert : ∀ j : Fin K, 2 ∣ j.val → ¬ 5 ∣ j.val → ¬ (d*j.val-1).Prime) :
    d*K ≤ r+1 := by
  by_contra! hlt
  have hk : k < K := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left d hn
    omega
  have eq : d*k-1 = r := by omega
  have hp' : (d*k-1).Prime := by rw [eq]; exact hp
  exact cert ⟨k,hk⟩ he h5 hp'

/-- A single supplier for 11 and 19 must be at least 3343, not just
417. The otherwise admissible prime 2089 is excluded by its factor 5
in the successor, since that factor has already been spent at 19. -/
theorem min_supplier_11_19 {r : ℕ}
    (hp : r.Prime) (hr : 2 < r) (hd : 209 ∣ r+1) (h5 : ¬ 5 ∣ r+1) :
    3343 ≤ r := by
  obtain ⟨k,hk⟩ := hd
  have he : 2 ∣ k := by
    have ho := hp.eq_two_or_odd
    omega
  have h5k : ¬ 5 ∣ k := by
    intro h
    apply h5
    rw [hk]
    exact dvd_mul_of_dvd_right h _
  have cert : ∀ j : Fin 16, 2 ∣ j.val → ¬ 5 ∣ j.val →
      ¬ (209*j.val-1).Prime := by
    intro j
    fin_cases j <;> norm_num
  have bound := lower_from_multiplier hk he h5k hp cert
  omega


/-- An absent odd prime not in the coefficient rules out every prime
whose successor it divides. Iterate this implication along decreasing
prime factors of successors; no unproved primality test is used. -/
theorem propagate_absence {a c K l r : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime)
    (E : 2^c*(2^a+1)*(∏ q ∈ S, (q+1)) = 2^a*K*(∏ q ∈ S,q))
    (hl : l.Prime) (hl2 : l ≠ 2) (hlK : ¬ l ∣ K)
    (hlS : l ∉ S) (hd : l ∣ r+1) : r ∉ S := by
  intro hr
  exact forbid_successor hs E hl hl2 hlK hlS hr hd

/-- General exact cancellation with a known prefix.  The two scalar
equalities are checked independently of the unbounded exponent. -/
theorem peel_prefix {a c c' K K' A B m : ℕ} {S D : Finset ℕ}
    (hD : D ⊆ S)
    (hA : (∏ q ∈ D, (q+1)) = A)
    (hB : (∏ q ∈ D,q) = B)
    (hleft : 2^c*A = m*2^c') (hright : K*B = m*K')
    (hm : 0 < m)
    (E : 2^c*(2^a+1)*(∏ q ∈ S, (q+1)) = 2^a*K*(∏ q ∈ S,q)) :
    2^c'*(2^a+1)*(∏ q ∈ S \ D, (q+1)) =
      2^a*K'*(∏ q ∈ S \ D,q) := by
  have hu : (∏ q ∈ S, (q+1)) = A*(∏ q ∈ S \ D, (q+1)) := by
    rw [← Finset.prod_sdiff (f := fun q : ℕ => q+1) hD, hA, Nat.mul_comm]
  have hv : (∏ q ∈ S,q) = B*(∏ q ∈ S \ D,q) := by
    rw [← Finset.prod_sdiff (f := fun q : ℕ => q) hD, hB, Nat.mul_comm]
  rw [hu,hv] at E
  apply Nat.eq_of_mul_eq_mul_left hm
  calc
    _ = (2^c*A)*(2^a+1)*(∏ q ∈ S \ D, (q+1)) := by rw [hleft]; ring
    _ = 2^c*(2^a+1)*(A*(∏ q ∈ S \ D, (q+1))) := by ring
    _ = 2^a*K*(B*(∏ q ∈ S \ D,q)) := E
    _ = 2^a*(K*B)*(∏ q ∈ S \ D,q) := by ring
    _ = _ := by rw [hright]; ring

/-- The left state of the accepted HardPrefix helper. -/
theorem peel_37 {a : ℕ} {S : Finset ℕ}
    (h : ({31,37} : Finset ℕ) ⊆ S)
    (E : 2^16*(2^a+1)*(∏ q ∈ S, (q+1)) = 2^a*73359*(∏ q ∈ S,q)) :
    2^22*(2^a+1)*(∏ q ∈ S \ ({31,37} : Finset ℕ), (q+1)) =
      2^a*4428567*(∏ q ∈ S \ ({31,37} : Finset ℕ),q) := by
  exact peel_prefix (A := 1216) (B := 1147) (m := 19)
    h (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide) E

/-- The right state of the accepted HardPrefix helper. -/
theorem peel_43 {a : ℕ} {S : Finset ℕ}
    (h : ({31,43} : Finset ℕ) ⊆ S)
    (E : 2^16*(2^a+1)*(∏ q ∈ S, (q+1)) = 2^a*73359*(∏ q ∈ S,q)) :
    2^23*(2^a+1)*(∏ q ∈ S \ ({31,43} : Finset ℕ), (q+1)) =
      2^a*8889777*(∏ q ∈ S \ ({31,43} : Finset ℕ),q) := by
  exact peel_prefix (A := 1408) (B := 1333) (m := 11)
    h (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide) E

#print axioms propagate_absence
#print axioms peel_prefix
#print axioms peel_37
#print axioms peel_43

#print axioms peel_five
#print axioms forbid_successor
#print axioms lower_from_multiplier
#print axioms min_supplier_11_19
end MathFleet.W99.SupplierLedger
