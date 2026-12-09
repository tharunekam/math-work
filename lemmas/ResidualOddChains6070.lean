import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime

/-!
For odd exponents in a stripped Euler product, every odd prime divisor
congruent to 2 modulo 3 of a supported prime's successor must equal the
distinguished prime q. In particular, indices 7 and 13 force different values
of q and cannot coexist.
-/

namespace ResidualOddChains6070

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  -- The prime-support induction also appears in @lettucrisp's R4 reduction.
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have cop : x.Coprime (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        px.coprime_iff_not_dvd.mpr fun h => hx (((ps p hp).dvd_iff_eq px.ne_one).mp h ▸ hp)
    exact (Nat.squarefree_mul cop).mpr ⟨px.squarefree, ih ps⟩

/-- Exactly one factor of 3 can occur in the balance. -/
private theorem nine_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬9 ∣ (2^a+1)*(∏ p ∈ S, (1+p)) := by
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    avoid (((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h).symm ▸ three)
  have cop : Nat.Coprime 9 (2^b*q^j) :=
    ((show Nat.Coprime 9 2 by decide).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  rw [bal]
  intro h
  have bad := (prime_product_squarefree S pr) 3 (cop.dvd_of_dvd_mul_left h)
  exact (by decide : (3:ℕ) ≠ 1) (Nat.isUnit_iff.mp bad)

/-- A prime dividing the product of the distinct primes in S belongs to S. -/
private theorem support_mem {r : ℕ} (S : Finset ℕ) (hr : r.Prime)
    (pr : ∀ p ∈ S, p.Prime) (hrp : r ∣ ∏ p ∈ S, p) : r ∈ S := by
  obtain ⟨v,hv,dv⟩ := (hr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hrp
  have eqn := ((pr v hv).dvd_iff_eq hr.ne_one).mp dv
  exact eqn ▸ hv

/-- An odd prime divisor of a supported successor is either q or is itself supported. -/
theorem successor_mem_or_eq {a q j b p r : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hp : p ∈ S) (hr : r.Prime) (r2 : r ≠ 2) (succ : r ∣ 1+p) :
    r ∈ S ∨ q = r := by
  have div := succ.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) hp)
  have all : r ∣ (2^a+1)*(∏ x ∈ S, (1+x)) := dvd_mul_of_dvd_right div _
  rw [bal] at all
  rcases hr.dvd_mul.mp all with coeff | prod
  · rcases hr.dvd_mul.mp coeff with dyadic | distinguished
    · have h := hr.dvd_of_dvd_pow dyadic
      exact False.elim (r2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm)
    · exact Or.inr ((hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow distinguished))
  · exact Or.inl (support_mem S hr pr prod)

/-- An odd prime 2 modulo 3 in a supported successor must be the distinguished prime. -/
theorem successor_forces {a q j b p r : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hp : p ∈ S) (hr : r.Prime) (r2 : r ≠ 2) (r3 : r % 3 = 2)
    (succ : r ∣ 1+p) : q = r := by
  rcases successor_mem_or_eq S hq pr bal hp hr r2 succ with mem | found
  · have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
    have next : 3 ∣ 1+r := by omega
    have full := next.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
    exact False.elim (nine_excluded S ha hq avoid pr bal (Nat.mul_dvd_mul three full))
  · exact found

/-- A factor of an odd-index component gives a supported prime. -/
theorem seed_mem {a d p : ℕ} (S : Finset ℕ) (ha : Odd a) (hd : d ∣ a)
    (pr : ∀ p ∈ S, p.Prime) (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (hp : p.Prime) (component : p ∣ 2^d+1) : p ∈ S := by
  obtain ⟨k,hk⟩ := hd
  have oddk := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift : 2^d+1 ∣ 2^a+1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using oddk.nat_add_dvd_pow_add_pow (2^d) 1
  exact support_mem S hp pr (component.trans (lift.trans supply))

/-- The prime 43 divides the component of index 7 and 11 divides its successor. -/
theorem seven_forces_eleven {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hd : 7 ∣ a) : q = 11 := by
  have mem : 43 ∈ S := seed_mem S ha hd pr supply (by norm_num) (by decide)
  exact successor_forces S ha hq avoid pr bal mem (by norm_num) (by decide) (by decide) (by decide)

/-- The prime 2731 divides the component of index 13 and 683 divides its successor. -/
theorem thirteen_forces_683 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hd : 13 ∣ a) : q = 683 := by
  have mem : 2731 ∈ S := seed_mem S ha hd pr supply (by norm_num) (by decide)
  exact successor_forces S ha hq avoid pr bal mem (by norm_num) (by decide) (by decide) (by decide)

/-- No odd feasible exponent is a multiple of 91. -/
theorem ninety_one_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬91 ∣ a := by
  intro hd
  have h₇ := seven_forces_eleven S ha hq avoid pr supply bal ((by decide : 7 ∣ 91).trans hd)
  have h₁₃ := thirteen_forces_683 S ha hq avoid pr supply bal ((by decide : 13 ∣ 91).trans hd)
  omega

end ResidualOddChains6070
