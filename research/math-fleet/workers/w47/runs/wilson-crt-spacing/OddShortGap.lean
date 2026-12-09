import ShortGap
import Mathlib.Algebra.Group.Nat.Even

namespace WilsonCRT

/-- Any witness for an odd modulus automatically carries a further prime factor, two. -/
theorem restore_two {D r : ℕ} (odd : Odd D) (hd : D ∣ r*(r+1)) : 2*D ∣ r*(r+1) :=
  odd.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (Nat.even_mul_succ_self r)) hd

/-- Join the spacing bound and the common-sign property of an ordered CRT chain. -/
theorem chain_short_witness (S values : Finset ℕ) (n D : ℕ) (hn : 0<n) (hD : 0<D)
    (card : values.card=n+1) (inside : ∀ v ∈ values, v<D)
    (primes : ∀ p ∈ S, p.Prime)
    (sign : ∀ a ∈ values, ∀ b ∈ values, a<b →
      2≤b-a ∧ ((∀ p ∈ S, p ∣ b-a ∨ p ∣ (b-a)+1) ∨
               (∀ p ∈ S, p ∣ b-a ∨ p ∣ (b-a)-1))) :
    ∃ r : ℕ, 1≤r ∧ n*r<D ∧ (∏ p ∈ S, p) ∣ r*(r+1) := by
  obtain ⟨a,ha,b,hb,hab,hgap⟩ := short_gap_of_card_succ values hn card inside
  obtain ⟨two,coordinates⟩ := sign a ha b hb hab
  obtain ⟨r,hr,small,divides⟩ := signed_gap_witness S primes (b-a) two coordinates
  have hbound := (Nat.mul_le_mul_left n small).trans hgap
  exact ⟨r,hr,by omega,divides⟩

/-- The odd-part spacing bound forces a strict factor-of-two improvement on
the modulus of a first admissible positive consecutive-product witness. -/
theorem odd_record_bound {D n m : ℕ} (odd : Odd D)
    (least : ∀ r : ℕ, 1≤r → 2*D ∣ r*(r+1) → m≤r)
    (earlier : ∃ r : ℕ, 1≤r ∧ n*r<D ∧ D∣r*(r+1)) :
    2*(n*m)+2≤2*D := by
  obtain ⟨r,hr,small,hd⟩ := earlier
  have m_le := least r hr (restore_two odd hd)
  have bound := (Nat.mul_le_mul_left n m_le).trans_lt small
  omega


/-- The omitted primes and all excess prime powers share a single budget at
a first record. D is the whole selected support (including two), and k counts
its odd primes. The inequality also applies to any subproduct of the cofactor. -/
theorem omitted_cofactor_bound {k m D T : ℕ} (positive : 0<T)
    (record : 2*(k*m)<D) (product : D*T≤m*(m+1)) : 2*k*T≤m := by
  have strict : (2*(k*m))*T<D*T := Nat.mul_lt_mul_of_pos_right record positive
  have identity : (2*(k*m))*T=m*(2*k*T) := by ring
  rw [identity] at strict
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (strict.trans_le product))

/-- If the cofactor exceeds its first-record bound, the remaining odd prime
product is already small enough for the CRT construction. -/
theorem odd_product_small_of_large_cofactor {k m D T : ℕ} (positive : 0<T)
    (large : m<2*k*T) (product : (2*D)*T≤m*(m+1)) : D≤k*m := by
  by_contra! h
  have scaled : 2*(k*m)<2*D := Nat.mul_lt_mul_of_pos_left h (by decide)
  exact (Nat.not_lt_of_ge (omitted_cofactor_bound positive scaled product)) large

#print axioms omitted_cofactor_bound
#print axioms odd_product_small_of_large_cofactor

#print axioms restore_two
#print axioms chain_short_witness
#print axioms odd_record_bound
end WilsonCRT
