import EisensteinCarryGap
import Mathlib.FieldTheory.Finite.Basic

namespace W91.EisensteinCarry

/-- At an inert prime cubing is an automorphism, including at zero. -/
theorem cube_injective_at_inert {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  let a := 2 * (p / 3) + 1
  have ha : 3 * a = (p - 1) + p := by dsimp [a]; omega
  have hp' : p - 1 + 1 = p := by omega
  have inverse_cube (x : ZMod p) : (x ^ 3) ^ a = x := by
    rw [← pow_mul, ha, pow_add, ZMod.pow_card, ← pow_succ, hp', ZMod.pow_card]
  intro x y h
  calc
    x = (x ^ 3) ^ a := (inverse_cube x).symm
    _ = (y ^ 3) ^ a := congrArg (fun z : ZMod p => z ^ a) h
    _ = y := inverse_cube y

theorem inert_zero_coordinates {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    {x y : ZMod p} (he : x ^ 2 - x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hc : x ^ 3 = (-y) ^ 3 := by
    linear_combination (x + y) * he
  have hxy : x = -y := cube_injective_at_inert hp hc
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by simpa using h)
    have hd' : p ∣ 3 := by exact_mod_cast hd
    have hb := Nat.le_of_dvd (by decide : 0 < 3) hd'
    have heq : p = 2 := by omega
    rw [heq] at hd'
    exact (by decide : ¬(2 : ℕ) ∣ 3) hd'
  have hz : (3 : ZMod p) * y ^ 2 = 0 := by
    rw [hxy] at he
    linear_combination he
  have hy : y = 0 := by simpa using (mul_eq_zero.mp hz).resolve_left hthree
  exact ⟨by simpa [hy] using hxy, hy⟩

theorem inert_divides_coordinates {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (u v : ℤ) (h : (p : ℤ) ∣ eisenstein u v) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (eisenstein u v) p).mpr h
  have hz : (u : ZMod p) ^ 2 - (u : ZMod p) * (v : ZMod p) + (v : ZMod p) ^ 2 = 0 := by
    simpa [eisenstein] using hcast
  obtain ⟨hu, hv⟩ := inert_zero_coordinates hp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv⟩

private theorem scale_norm (p u v : ℤ) :
    eisenstein (p * u) (p * v) = p ^ 2 * eisenstein u v := by
  unfold eisenstein
  ring

/-- The obstruction used to certify every site of the elementary long-gap construction.
The valuation hypothesis is expressed by an exact factorization to avoid a positivity convention. -/
theorem odd_inert_valuation_excludes {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (c : ℤ) (hc : ¬(p : ℤ) ∣ c) (a : ℕ) (u v : ℤ) :
    eisenstein u v ≠ (p : ℤ) ^ (2 * a + 1) * c := by
  have hp₀ : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  induction a generalizing u v with
  | zero =>
    intro he
    simp only [Nat.mul_zero, Nat.zero_add, pow_one] at he
    obtain ⟨⟨u', hu⟩, ⟨v', hv⟩⟩ := inert_divides_coordinates hp u v ⟨c, he⟩
    rw [hu, hv, scale_norm] at he
    apply hc
    refine ⟨eisenstein u' v', ?_⟩
    apply mul_left_cancel₀ hp₀
    calc
      (p : ℤ) * c = (p : ℤ)^2 * eisenstein u' v' := he.symm
      _ = _ := by ring
  | succ a ih =>
    intro he
    have hpow : (p : ℤ) ^ (2 * (a + 1) + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2*a+1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_assoc] at he
    have hd : (p : ℤ) ∣ eisenstein u v := by
      refine ⟨(p : ℤ) * ((p : ℤ) ^ (2*a+1) * c), ?_⟩
      rw [he]
      ring
    obtain ⟨⟨u', hu⟩, ⟨v', hv⟩⟩ := inert_divides_coordinates hp u v hd
    rw [hu, hv, scale_norm] at he
    exact ih u' v' (mul_left_cancel₀ (pow_ne_zero 2 hp₀) he)

end W91.EisensteinCarry
