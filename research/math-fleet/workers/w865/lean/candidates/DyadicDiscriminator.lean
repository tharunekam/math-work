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

/-- The triangular exponents are distinct modulo 2^a on the first 2^a indices. -/
private theorem dyadic_triangle (a n j k : ℕ) (hn : n ≤ 2 ^ a)
    (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
    ¬ 2 ^ a ∣ (k * (k - 1) / 2 - j * (j - 1) / 2) := by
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
  have he : (k - j) * (j + k - 1) = 2 * (2 ^ a * u) := by omega
  have hdiv : 2 ^ (a+1) ∣ (k-j) * (j+k-1) := by
    refine ⟨u, ?_⟩
    rw [he, pow_succ]
    ring
  have hpow : 2 ^ (a+1) = 2 * 2 ^ a := by rw [pow_succ, Nat.mul_comm]
  by_cases hx : 2 ∣ k-j
  · have hy : ¬ 2 ∣ j+k-1 := by omega
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hy).pow_left (a+1)
    have hd := Nat.le_of_dvd (show 0 < k-j by omega) (hc.dvd_of_dvd_mul_right hdiv)
    omega
  · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hx).pow_left (a+1)
    have hd := Nat.le_of_dvd (show 0 < j+k-1 by omega) (hc.dvd_of_dvd_mul_left hdiv)
    omega

/-- A prime permitting a signed base with order 2^a separates all 2^a triangular powers. -/
theorem dyadic_order_bounds_leastModulus (c : ℤ) (a n p : ℕ) (hp : p.Prime)
    (hn : n ≤ 2 ^ a) (htwo : (2 : ZMod p) ≠ 0) (u : (ZMod p)ˣ)
    (hc : (u : ZMod p) = (c : ZMod p)) (horder : orderOf u = 2 ^ a) :
    OMA.S_oeis_a392775.leastModulus c n ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  let T (k : ℕ) := k * (k - 1) / 2
  have separate (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
      ¬ (2 * c ^ T j ≡ 2 * c ^ T k [ZMOD (p : ℤ)]) := by
    intro he
    have hcast := (ZMod.intCast_eq_intCast_iff _ _ p).mpr he
    have hm : (2 : ZMod p) * (c : ZMod p) ^ T j =
        2 * (c : ZMod p) ^ T k := by simpa using hcast
    have hc' : (c : ZMod p) ^ T j = (c : ZMod p) ^ T k := mul_left_cancel₀ htwo hm
    have hu : u ^ T j = u ^ T k := Units.ext (by simpa [hc] using hc')
    have hmod : T j ≡ T k [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hu
    rw [horder] at hmod
    have hprod : j * (j - 1) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hmono : T j ≤ T k := by dsimp [T]; omega
    exact dyadic_triangle a n j k hn hj hjk hk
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
