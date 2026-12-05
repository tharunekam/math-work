import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.ImaginaryQuadraticPowers

private def form (d : ℕ) (u v : ℤ) : ℤ := u^2+(d:ℤ)*v^2

/-- A nonzero square coefficient reduces the form modulo p to a sum of two
squares. At p=3 modulo 4 the only zero is the zero vector. -/
theorem prime_dvd_coordinates {d p : ℕ} (hp : p.Prime) (h4 : p%4=3) {r : ℤ}
    (hr : (p:ℤ) ∣ r^2-(d:ℤ)) (unit : ¬(p:ℤ) ∣ r) (u v : ℤ)
    (div : (p:ℤ) ∣ u^2+(d:ℤ)*v^2) : (p:ℤ) ∣ u ∧ (p:ℤ) ∣ v := by
  letI : Fact p.Prime := ⟨hp⟩
  have residue := (ZMod.intCast_zmod_eq_zero_iff_dvd (r^2-(d:ℤ)) p).mpr hr
  have sq : (r:ZMod p)^2=(d:ZMod p) := sub_eq_zero.mp (by
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast] using residue)
  have rne : (r:ZMod p)≠0 := fun h => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp h)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (u^2+(d:ℤ)*v^2) p).mpr div
  have sum : (u:ZMod p)^2+(d:ZMod p)*(v:ZMod p)^2=0 := by
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast] using zero
  have opposite : (u:ZMod p)^2=-((r:ZMod p)*(v:ZMod p))^2 := by
    rw [mul_pow,sq]
    linear_combination sum
  have vzero : (v:ZMod p)=0 := by
    by_contra vn
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (mul_ne_zero rne vn) opposite) h4
  have usq : (u:ZMod p)^2=0 := by simpa only [vzero,mul_zero,zero_pow (by decide : 2≠0),neg_zero] using opposite
  have uzero : (u:ZMod p)=0 := by simpa only [pow_two,mul_eq_zero,or_self] using usq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp uzero,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp vzero⟩

/- The homogeneous descent follows the argument of the W50 EisensteinInert
module at commit 39a55ce2347f5a6671da8890cce3b16ccc39e8d8. -/
private theorem scale (d : ℕ) (t u v : ℤ) : form d (t*u) (t*v) = t^2 * form d u v := by
  unfold form
  ring

private theorem descend {d p : ℕ} (hp : p.Prime) (h4 : p%4=3) {r : ℤ}
    (hr : (p:ℤ) ∣ r^2-(d:ℤ)) (unit : ¬(p:ℤ) ∣ r) (e : ℕ) :
    ∀ u v : ℤ, (p : ℤ)^(2*e) ∣ form d u v → (p : ℤ)^e ∣ u ∧ (p : ℤ)^e ∣ v := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro u v h
    have power : (p : ℤ)^(2*(e+1)) = (p : ℤ)^2 * (p : ℤ)^(2*e) := by
      rw [show 2*(e+1) = 2+2*e by omega, pow_add]
    rw [power] at h
    have first : (p : ℤ) ∣ form d u v := by
      obtain ⟨k,hk⟩ := h
      refine ⟨(p : ℤ)*(p : ℤ)^(2*e)*k, ?_⟩
      rw [hk]
      ring
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := prime_dvd_coordinates hp h4 hr unit u v first
    rw [ha,hb,scale] at h
    have nz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have smaller : (p : ℤ)^(2*e) ∣ form d a b := by
      obtain ⟨k,hk⟩ := h
      refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 nz) ?_⟩
      exact hk.trans (mul_assoc _ _ _)
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := ih a b smaller
    constructor
    · refine ⟨s, ?_⟩
      rw [ha,hs,pow_succ]
      ring
    · refine ⟨t, ?_⟩
      rw [hb,ht,pow_succ]
      ring

/-- If p is 3 modulo 4 and d is a nonzero square modulo p, then powers of
p in the positive diagonal norm are exactly powers in both coordinates. -/
theorem prime_power_iff {d p : ℕ} (hp : p.Prime) (h4 : p%4=3) {r : ℤ}
    (hr : (p:ℤ) ∣ r^2-(d:ℤ)) (unit : ¬(p:ℤ) ∣ r) (e : ℕ) (u v : ℤ) :
    (p:ℤ)^(2*e) ∣ u^2+(d:ℤ)*v^2 ↔ (p:ℤ)^e ∣ u ∧ (p:ℤ)^e ∣ v := by
  change (p : ℤ)^(2*e) ∣ form d u v ↔ _
  constructor
  · exact descend hp h4 hr unit e u v
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨form d a b, ?_⟩
    rw [ha,hb,scale,show 2*e = e+e by omega,pow_add,pow_two]

end Erdos132.ImaginaryQuadraticPowers

#print axioms Erdos132.ImaginaryQuadraticPowers.prime_dvd_coordinates
#print axioms Erdos132.ImaginaryQuadraticPowers.prime_power_iff
