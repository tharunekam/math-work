prelude
import Init.Classical
import Init.Omega
import Init.Data.Nat.Lcm

namespace ReserveReflection

/-- Two disjoint pairs admit just two ways for a third pair to meet both. -/
theorem crossed_options {p q u v r w : Nat} (pq : p ≠ q) (uv : u ≠ v)
    (first : r = p ∨ w = u) (second : r = q ∨ w = v) :
    (r = p ∧ w = v) ∨ (r = q ∧ w = u) := by
  cases first with
  | inl rp =>
    cases second with
    | inl rq => exact False.elim (pq (rp.symm.trans rq))
    | inr wv => exact Or.inl ⟨rp, wv⟩
  | inr wu =>
    cases second with
    | inl rq => exact Or.inr ⟨rq, wu⟩
    | inr wv => exact False.elim (uv (wu.symm.trans wv))

/-- If two different rows remain possible for the second site and every option is
    blocked by each of the first site's two disjoint options, both crossed pairs occur. -/
theorem both_crossed (option : Nat → Nat → Prop) {p q u v : Nat}
    (pq : p ≠ q) (uv : u ≠ v)
    (blocked : ∀ r w, option r w → (r = p ∨ w = u) ∧ (r = q ∨ w = v))
    (two : ∃ r s w z, option r w ∧ option s z ∧ r ≠ s) :
    option p v ∧ option q u := by
  obtain ⟨r, s, w, z, hr, hs, rs⟩ := two
  have br := blocked r w hr
  have bs := blocked s z hs
  cases crossed_options pq uv br.1 br.2 with
  | inl rp =>
    cases crossed_options pq uv bs.1 bs.2 with
    | inl sp => exact False.elim (rs (rp.1.trans sp.1.symm))
    | inr sq => exact ⟨by simpa only [rp.1, rp.2] using hr, by simpa only [sq.1, sq.2] using hs⟩
  | inr rq =>
    cases crossed_options pq uv bs.1 bs.2 with
    | inl sp => exact ⟨by simpa only [sp.1, sp.2] using hs, by simpa only [rq.1, rq.2] using hr⟩
    | inr sq => exact False.elim (rs (rq.1.trans sq.1.symm))

private theorem equal_of_three {a b p q bound : Nat}
    (ha : a < bound) (hb : b < bound) (spacing : bound ≤ Nat.lcm 2 (Nat.lcm p q))
    (even : a % 2 = b % 2) (atp : a % p = b % p) (atq : a % q = b % q) :
    a = b := by
  have small {x y : Nat} (hy : y < bound) (lt : x < y)
      (two : y % 2 = x % 2) (first : y % p = x % p) (second : y % q = x % q) : False := by
    have divisor := Nat.lcm_dvd
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq two))
      (Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq first))
        (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq second)))
    have := Nat.le_of_dvd (show 0 < y - x by omega) divisor
    omega
  cases Nat.lt_or_ge a b with
  | inl lt => exact False.elim (small hb lt even.symm atp.symm atq.symm)
  | inr ba =>
    cases Nat.eq_or_lt_of_le ba with
    | inl eq => exact eq.symm
    | inr lt => exact False.elim (small ha lt even atp atq)

/-- An actual blocked pair of sites forces an exact arithmetic reflection. The hypothesis
    on the least common multiple also handles different interval and modulus choices. -/
theorem exact_reflection (option : Nat → Nat → Prop) {d e p q u v width : Nat}
    (pq : p ≠ q) (uv : u ≠ v) (hd : d < width) (he : e < width)
    (hu : u < width) (hv : v < width) (spacing : 2 * width ≤ Nat.lcm 2 (Nat.lcm p q))
    (parity : (d + e) % 2 = (u + v) % 2) (dp : d % p = u % p) (dq : d % q = v % q)
    (valid : ∀ r w, option r w → e % r = w % r)
    (blocked : ∀ r w, option r w → (r = p ∨ w = u) ∧ (r = q ∨ w = v))
    (two : ∃ r s w z, option r w ∧ option s z ∧ r ≠ s) : d + e = u + v := by
  obtain ⟨pv, qu⟩ := both_crossed option pq uv blocked two
  have ep := valid p v pv
  have eq := valid q u qu
  apply equal_of_three (p := p) (q := q) (bound := 2 * width) (by omega) (by omega) spacing parity
  · rw [Nat.add_mod, Nat.add_mod u v p, dp, ep]
  · rw [Nat.add_mod, Nat.add_mod u v q, dq, eq, Nat.add_comm (v % q) (u % q)]

end ReserveReflection

#print axioms ReserveReflection.crossed_options
#print axioms ReserveReflection.both_crossed
#print axioms ReserveReflection.exact_reflection
