import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-! Integer scales and exact exponents for the sampled Sidon-block construction. -/

namespace DenseSidon.SampledScales

def scale (a : ℕ) : ℕ := 2^a

def nextDegree (a : ℕ) : ℕ := (3*a)/2+1

theorem scale_fourth_lower (a : ℕ) :
    4*(scale a)^6 ≤ (scale (nextDegree a))^4 := by
  calc
    4*(scale a)^6 = (2:ℕ)^2 * ((2:ℕ)^a)^6 := rfl
    _ = (2:ℕ)^(2+a*6) := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ (2:ℕ)^(nextDegree a*4) :=
      Nat.pow_le_pow_right (by decide) (by unfold nextDegree; omega)
    _ = _ := Nat.pow_mul _ _ _

theorem scale_fourth_upper (a : ℕ) :
    (scale (nextDegree a))^4 ≤ 16*(scale a)^6 := by
  calc
    (scale (nextDegree a))^4 = (2:ℕ)^(nextDegree a*4) := (Nat.pow_mul _ _ _).symm
    _ ≤ (2:ℕ)^(4+a*6) :=
      Nat.pow_le_pow_right (by decide) (by unfold nextDegree; omega)
    _ = (2:ℕ)^4 * ((2:ℕ)^a)^6 := by rw [Nat.pow_add, Nat.pow_mul]
    _ = _ := rfl

theorem scale_doubles (a : ℕ) : 2*scale a ≤ scale (nextDegree a) := by
  calc
    2*scale a = (2:ℕ)^(1+a) := by simp [scale, Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold nextDegree; omega)

theorem sampled_mass_step {a m : ℕ} (upper : m ≤ (scale a)^4) :
    (scale (nextDegree a))^4 ≤ 16*(m+(scale a)^6) ∧
      m+(scale a)^6 ≤ (scale (nextDegree a))^4 := by
  have positive : 0 < scale a := Nat.pow_pos (by decide)
  have short : m ≤ (scale a)^6 := upper.trans (Nat.pow_le_pow_right positive (by decide))
  have lo := scale_fourth_lower a
  have hi := scale_fourth_upper a
  omega

theorem sample_parameter_fits {t m : ℕ} (large : 16 ≤ t) (mass : t^4 ≤ 16*m) :
    t^3 ≤ m := by
  have hd : 16*t^3 ≤ t*t^3 := Nat.mul_le_mul_right _ large
  have eq : t*t^3 = t^4 := by ring
  omega

theorem prime_for_sample {t : ℕ} (positive : 0 < t) :
    ∃ p : ℕ, p.Prime ∧ 4*t^7+1 ≤ p-1 ∧ p*p ≤ 144*t^14 := by
  obtain ⟨p, hp, above, below⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4*t^7+1) (by omega)
  have ht : 0 < t^7 := Nat.pow_pos positive
  have cap : p ≤ 12*t^7 := by omega
  exact ⟨p, hp, by omega, (Nat.mul_le_mul cap cap).trans_eq (by ring)⟩

theorem translate_room {t old width : ℕ} (ht : 0<t)
    (previous : old ≤ 128*t^14) (radius : width ≤ 144*t^14) :
    let L := 2*old+width+1
    2*old < L ∧ old+(L+width) < L+L ∧ L+width ≤ 1024*t^14 := by
  have one : 0<t^14 := Nat.pow_pos ht
  dsimp
  omega

theorem next_radius (a : ℕ) :
    1024*(scale a)^14 ≤ 128*(scale (nextDegree a))^14 := by
  have bigger := Nat.pow_le_pow_left (scale_doubles a) 14
  have eq : (2*scale a)^14 = 16384*(scale a)^14 := by ring
  omega

theorem all_cutoff_bound {N t m : ℕ} (height : N ≤ 1024*t^14)
    (density : t^4 ≤ 16*m) :
    N^2 ≤ (1024^2*16^7)*m^7 := by
  calc
    N^2 ≤ (1024*t^14)^2 := Nat.pow_le_pow_left height _
    _ = 1024^2*(t^4)^7 := by ring
    _ ≤ 1024^2*(16*m)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left density _)
    _ = _ := by ring

theorem cofinal_bound {N t m : ℕ} (height : N ≤ 1024*t^14) (peak : t^6 ≤ m) :
    N^3 ≤ 1024^3*m^7 := by
  calc
    N^3 ≤ (1024*t^14)^3 := Nat.pow_le_pow_left height _
    _ = 1024^3*(t^6)^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left peak _)

end DenseSidon.SampledScales

#print axioms DenseSidon.SampledScales.sampled_mass_step
#print axioms DenseSidon.SampledScales.prime_for_sample
#print axioms DenseSidon.SampledScales.all_cutoff_bound
#print axioms DenseSidon.SampledScales.cofinal_bound
