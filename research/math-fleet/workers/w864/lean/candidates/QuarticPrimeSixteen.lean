import OMAStatements.S_mse_3336724
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

namespace MathFleet.W864

private theorem divisor_of_eight (d : ℕ) (hd : d ∣ 8) (hn : ¬ d ∣ 4) : d = 8 := by
  have hle : d ≤ 8 := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> norm_num at *

theorem quartic_prime_sixteen (p l s : ℕ) (hp : p.Prime) (hl : l.Prime)
    (hodd : 2 < l) (hmod : p % l = 1) (hdiv : p ∣ (2 ^ s * l) ^ 4 + 1) :
    p % 16 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  have hp2 : p ≠ 2 := by
    intro eq
    subst p
    rw [Nat.mod_eq_of_lt hodd] at hmod
    omega
  have hpbig : 2 < p := by have := hp.two_le; omega
  let x : ZMod p := 2 ^ s * (l : ZMod p)
  have hz := (ZMod.natCast_eq_zero_iff ((2 ^ s * l) ^ 4 + 1) p).2 hdiv
  have ha : x ^ 4 + 1 = 0 := by simpa [x] using hz
  have hx : x ≠ 0 := by intro e; simp [e] at ha
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro e
    have hpdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 e
    have := Nat.le_of_dvd (by decide : 0 < 2) hpdiv
    omega
  have hn4 : x ^ 4 ≠ 1 := by
    intro e
    apply htwo
    calc
      (2 : ZMod p) = 1 + 1 := by ring
      _ = 0 := by simpa only [e] using ha
  have hfour : x ^ 4 = -1 := by linear_combination ha
  have height : x ^ 8 = 1 := by
    calc
      x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hfour]; norm_num
  have hord : orderOf x = 8 := divisor_of_eight _ (orderOf_dvd_of_pow_eq_one height)
    (fun hd => hn4 (orderOf_dvd_iff_pow_eq_one.mp hd))
  have ht := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  rw [hord] at ht
  obtain ⟨b, hb⟩ := ht
  have hp8 : p % 8 = 1 := by omega
  have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl hp8)
  have hpl : (p : ZMod l) = 1 := by
    calc
      (p : ZMod l) = ((p % l : ℕ) : ZMod l) := (ZMod.natCast_mod p l).symm
      _ = 1 := by simp [hmod]
  have hsql : IsSquare (l : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1)
      (by omega : l ≠ 2)).2 (by rw [hpl]; exact ⟨1, by simp⟩)
  have hsq : IsSquare x := by
    obtain ⟨u, hu⟩ := hsq2
    obtain ⟨v, hv⟩ := hsql
    refine ⟨u ^ s * v, ?_⟩
    change (2 : ZMod p) ^ s * (l : ZMod p) = (u ^ s * v) * (u ^ s * v)
    rw [hu, hv, mul_pow]
    ring
  have half := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p hx).1 hsq)
  rw [hord] at half
  obtain ⟨j, hj⟩ := half
  omega

end MathFleet.W864
