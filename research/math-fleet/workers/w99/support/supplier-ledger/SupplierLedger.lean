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
theorem forbid_successor {a l : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime)
    (E : 2^16*(2^a+1)*(∏ q ∈ S, (q + 1)) = 2^a*73359*(∏ q ∈ S,q))
    (hl : l.Prime) (hl2 : l ≠ 2) (hlc : ¬ l ∣ 73359)
    (hlS : l ∉ S) {r : ℕ} (hr : r ∈ S) : ¬ l ∣ r+1 := by
  intro hd
  have hsprod : r+1 ∣ ∏ q ∈ S, (q + 1) := Finset.dvd_prod_of_mem (fun q => q+1) hr
  have hleft : l ∣ 2^16*(2^a+1)*(∏ q ∈ S, (q + 1)) :=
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

#print axioms peel_five
#print axioms forbid_successor
#print axioms lower_from_multiplier
#print axioms min_supplier_11_19
end MathFleet.W99.SupplierLedger
