import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

namespace MathFleet.W865

private theorem twice_triangle (k : ℕ) :
    2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => decide
  | succ t =>
    rw [Nat.succ_sub_one]
    by_cases ht : t % 2 = 0
    · obtain ⟨s, hs⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      subst t
      change 2 * (((2 * s + 1) * (2 * s)) / 2) = (2 * s + 1) * (2 * s)
      have h : (2 * s + 1) * (2 * s) = 2 * ((2 * s + 1) * s) := by ring
      rw [h]
      omega
    · obtain ⟨s, hs⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      subst t
      change 2 * (((2 * s + 1 + 1) * (2 * s + 1)) / 2) =
        (2 * s + 1 + 1) * (2 * s + 1)
      have h : (2 * s + 1 + 1) * (2 * s + 1) = 2 * ((s + 1) * (2 * s + 1)) := by ring
      rw [h]
      omega

/-- For a prime q, the triangular exponents in the first (q+1)/2 positions
of the registered sequence have pairwise differences prime to q. -/
theorem prime_avoids_triangle_difference (q n j k : ℕ) (hq : q.Prime)
    (hn : 2 * n ≤ q + 1) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
    ¬ q ∣ (k * (k - 1) / 2 - j * (j - 1) / 2) := by
  have hjd : j * (j - 1) ≤ k * (k - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle : j * (j - 1) / 2 ≤ k * (k - 1) / 2 := by omega
  have hprod : (k - j) * (j + k - 1) + j * (j - 1) = k * (k - 1) := by
    obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, k = (a + 1) + (b + 1) := ⟨k - j - 1, by omega⟩
    subst j
    subst k
    have h₁ : a + 1 + (b + 1) - (a + 1) = b + 1 := by omega
    have h₂ : a + 1 + (a + 1 + (b + 1)) - 1 = a + (a + 1 + (b + 1)) := by omega
    have h₃ : a + 1 + (b + 1) - 1 = a + (b + 1) := by omega
    have h₄ : a + 1 - 1 = a := by omega
    rw [h₁, h₂, h₃, h₄]
    ring
  intro h
  obtain ⟨u, hu⟩ := h
  have htwok := twice_triangle k
  have htwoj := twice_triangle j
  have he : (k - j) * (j + k - 1) = 2 * (q * u) := by omega
  have hdiv : q ∣ (k - j) * (j + k - 1) :=
    ⟨2 * u, by rw [he]; ring⟩
  rcases hq.dvd_mul.mp hdiv with hsmall | hsum
  · have := Nat.le_of_dvd (show 0 < k - j by omega) hsmall
    omega
  · have := Nat.le_of_dvd (show 0 < j + k - 1 by omega) hsum
    omega

/-- A prime 2q+1 bounds the actual registered infimum whenever the residue
of c is a unit whose square is not one.  The prefix length is (q+1)/2. -/
theorem safe_prime_bounds_leastModulus (c : ℤ) (n p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hsafe : p = 2 * q + 1)
    (hn : 2 * n ≤ q + 1) (hc : (c : ZMod p) ≠ 0)
    (hsq : (c : ZMod p) ^ 2 ≠ 1) :
    OMA.S_oeis_a392775.leastModulus c n ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := Units.mk0 _ hc
  have hq2 : 2 ≤ q := hq.two_le
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have horder : orderOf (u ^ 2) = q := by
    have he : (u ^ 2) ^ q = 1 := by
      rw [← pow_mul]
      have hdeg : 2 * q = p - 1 := by omega
      rw [hdeg]
      exact ZMod.units_pow_card_sub_one_eq_one p u
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one he) with h | h
    · have hx := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) (orderOf_eq_one_iff.mp h)
      exact (hsq (by simpa [u] using hx)).elim
    · exact h
  let T (k : ℕ) := k * (k - 1) / 2
  have separate (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
      ¬ (2 * c ^ T j ≡ 2 * c ^ T k [ZMOD (p : ℤ)]) := by
    intro he
    have hcast := (ZMod.intCast_eq_intCast_iff _ _ p).mpr he
    have hm : (2 : ZMod p) * (c : ZMod p) ^ T j =
        2 * (c : ZMod p) ^ T k := by simpa using hcast
    have hc' : (c : ZMod p) ^ T j = (c : ZMod p) ^ T k := mul_left_cancel₀ htwo hm
    have hu : u ^ T j = u ^ T k := Units.ext (by simpa [u] using hc')
    have hh : (u ^ 2) ^ T j = (u ^ 2) ^ T k := by
      rw [pow_right_comm u 2 (T j), pow_right_comm u 2 (T k), hu]
    have hmod : T j ≡ T k [MOD orderOf (u ^ 2)] := pow_eq_pow_iff_modEq.mp hh
    rw [horder] at hmod
    have hprod : j * (j - 1) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hmono : T j ≤ T k := by dsimp [T]; omega
    exact prime_avoids_triangle_difference q n j k hq hn hj hjk hk
      ((Nat.modEq_iff_dvd' hmono).mp hmod)
  unfold OMA.S_oeis_a392775.leastModulus
  apply csInf_le (show BddBelow _ from ⟨0, fun x _ => Nat.zero_le x⟩)
  refine ⟨hp.pos, ?_⟩
  intro j hj k hk he
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_Icc.mp hk
  rcases lt_trichotomy j k with h | h | h
  · exact (separate j k hj'.1 h hk'.2 he).elim
  · exact h
  · exact (separate k j hk'.1 h hj'.2 he.symm).elim

end MathFleet.W865
