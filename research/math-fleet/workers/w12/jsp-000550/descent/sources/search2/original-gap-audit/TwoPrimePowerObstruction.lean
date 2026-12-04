import Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JSP550OwnerDeterminant
open Finset

private theorem window_cross_bound {n m k A B C D : ℕ}
    (hA : n < A) (hA' : A ≤ n+k) (hB' : B ≤ m+k)
    (hC' : C ≤ n+k) (hD : m < D) :
    B*C ≤ D*A + (k-1)*(m+n+2*k) := by
  have hCA : C ≤ A + (k-1) := by omega
  have hBD : B ≤ D + (k-1) := by omega
  calc
    B*C ≤ B*(A+(k-1)) := Nat.mul_le_mul_left _ hCA
    _ = B*A+B*(k-1) := by ring
    _ ≤ (D+(k-1))*A+B*(k-1) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hBD) _
    _ = D*A+(k-1)*(A+B) := by ring
    _ ≤ D*A+(k-1)*(m+n+2*k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

private theorem cofactors_equal {p q r s u v cap : ℕ}
    (hcap : cap < p*q)
    (h₁ : (p*r)*(q*v) ≤ (q*s)*(p*u)+cap)
    (h₂ : (q*s)*(p*u) ≤ (p*r)*(q*v)+cap) : r*v = s*u := by
  rcases lt_trichotomy (r*v) (s*u) with h | h | h
  · have hmul := Nat.mul_le_mul_left (p*q) (Nat.succ_le_of_lt h)
    nlinarith only [hmul, h₂, hcap]
  · exact h
  · have hmul := Nat.mul_le_mul_left (p*q) (Nat.succ_le_of_lt h)
    nlinarith only [hmul, h₁, hcap]

/-- Two prime powers with coprime later cofactors and product larger than
the cross-determinant bound obstruct even one-way interval LCM divisibility. -/
theorem two_prime_power_obstruction {m n k p q e f r s : ℕ}
    (hk : 0 < k) (hsep : n+k ≤ m) (hp : p.Prime) (hq : q.Prime)
    (hr : m < p^e*r) (hr' : p^e*r ≤ m+k)
    (hs : m < q^f*s) (hs' : q^f*s ≤ m+k)
    (hcop : r.Coprime s) (hbig : (k-1)*(m+n+2*k) < p^e*q^f) :
    ¬ lcmInterval m k ∣ lcmInterval n k := by
  intro hdiv
  have locate (a d b : ℕ) (ha : a.Prime) (hb : m < a^d*b) (hb' : a^d*b ≤ m+k) :
      ∃ u, n < a^d*u ∧ a^d*u ≤ n+k := by
    have hL := (JSP550Transport.primePower_dvd_interval_iff m k a d hk ha).mpr
      ⟨a^d*b, hb, hb', dvd_mul_right _ _⟩
    obtain ⟨A, hA, hA', t, rfl⟩ :=
      (JSP550Transport.primePower_dvd_interval_iff n k a d hk ha).mp (hL.trans hdiv)
    exact ⟨t, hA, hA'⟩
  obtain ⟨u, hu, hu'⟩ := locate p e r hp hr hr'
  obtain ⟨v, hv, hv'⟩ := locate q f s hq hs hs'
  have h₁ := window_cross_bound hu hu' hr' hv' hs
  have h₂ := window_cross_bound hv hv' hs' hu' hr
  have heq := cofactors_equal hbig h₁ h₂
  have hru : r ∣ u := hcop.dvd_of_dvd_mul_left (heq ▸ dvd_mul_right r v)
  have huPos : 0 < u := by
    by_contra! hz
    have := Nat.eq_zero_of_le_zero hz
    simp_all
  have huLt : u < r := by
    by_contra! hz
    have := Nat.mul_le_mul_left (p^e) hz
    omega
  exact (Nat.not_le_of_lt huLt) (Nat.le_of_dvd huPos hru)

end JSP550OwnerDeterminant

#print axioms JSP550OwnerDeterminant.two_prime_power_obstruction
