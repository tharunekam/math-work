import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.EisensteinInert

/-- The norm form for the basis 1, ω of the Eisenstein integers. -/
def norm (u v : ℤ) : ℤ := u^2 - u*v + v^2

private theorem cube_injective {p : ℕ} [hp : Fact p.Prime] (inert : p % 3 = 2) :
    Function.Injective (fun z : ZMod p => z^3) := by
  let k := p / 3
  have size : p = 3*k+2 := by dsimp [k]; omega
  have positive := hp.out.pos
  have recover (z : ZMod p) : (z^3)^(2*k+1) = z := by
    calc
      (z^3)^(2*k+1) = z^((p-1)+p) := by
        rw [← pow_mul]
        congr 1
        omega
      _ = z^(p-1) * z^p := pow_add _ _ _
      _ = z^(p-1) * z := by rw [ZMod.pow_card]
      _ = z^((p-1)+1) := (pow_succ _ _).symm
      _ = z^p := by rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
      _ = z := ZMod.pow_card z
  intro x y h
  exact (recover x).symm.trans ((congrArg (fun t : ZMod p => t^(2*k+1)) h).trans (recover y))

private theorem zeros {p : ℕ} [hp : Fact p.Prime] (inert : p % 3 = 2)
    (x y : ZMod p) (h : x^2-x*y+y^2 = 0) : x = 0 ∧ y = 0 := by
  have cubes : x^3 = (-y)^3 := calc
    _ = (x+y)*(x^2-x*y+y^2)-y^3 := by ring
    _ = _ := by rw [h]; ring
  have opposite : x = -y := cube_injective inert cubes
  have three : (3 : ZMod p) ≠ 0 := by
    intro bad
    have div : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp bad
    have eq := (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 3)).mp div
    omega
  have product : (3 : ZMod p)*y^2 = 0 := calc
    _ = (-y)^2-(-y)*y+y^2 := by ring
    _ = _ := by simpa only [opposite] using h
  have square := (mul_eq_zero.mp product).resolve_left three
  have hy : y = 0 := by simpa only [pow_two,mul_eq_zero,or_self] using square
  exact ⟨by simpa only [hy,neg_zero] using opposite, hy⟩

/-- At an inert prime the norm vanishes modulo p only at the zero pair. -/
theorem prime_dvd_coordinates {p : ℕ} (hp : p.Prime) (inert : p % 3 = 2)
    (u v : ℤ) (div : (p : ℤ) ∣ norm u v) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (norm u v) p).mpr div
  have casted : (u : ZMod p)^2 - (u : ZMod p)*(v : ZMod p) + (v : ZMod p)^2 = 0 := by
    simpa only [norm, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul] using h
  obtain ⟨left,right⟩ := zeros inert (u : ZMod p) (v : ZMod p) casted
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp left,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp right⟩

private theorem scale (t u v : ℤ) : norm (t*u) (t*v) = t^2 * norm u v := by
  unfold norm
  ring

private theorem descend {p : ℕ} (hp : p.Prime) (inert : p % 3 = 2) (e : ℕ) :
    ∀ u v : ℤ, (p : ℤ)^(2*e) ∣ norm u v → (p : ℤ)^e ∣ u ∧ (p : ℤ)^e ∣ v := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro u v h
    have power : (p : ℤ)^(2*(e+1)) = (p : ℤ)^2 * (p : ℤ)^(2*e) := by
      rw [show 2*(e+1) = 2+2*e by omega, pow_add]
    rw [power] at h
    have first : (p : ℤ) ∣ norm u v := by
      obtain ⟨k,hk⟩ := h
      refine ⟨(p : ℤ)*(p : ℤ)^(2*e)*k, ?_⟩
      rw [hk]
      ring
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := prime_dvd_coordinates hp inert u v first
    rw [ha,hb,scale] at h
    have nz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have smaller : (p : ℤ)^(2*e) ∣ norm a b := by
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

/-- A squared prime power divides the Eisenstein norm exactly when the
corresponding prime power divides both integer coordinates. This includes 2. -/
theorem prime_power_iff {p : ℕ} (hp : p.Prime) (inert : p % 3 = 2) (e : ℕ) (u v : ℤ) :
    (p : ℤ)^(2*e) ∣ u^2-u*v+v^2 ↔ (p : ℤ)^e ∣ u ∧ (p : ℤ)^e ∣ v := by
  change (p : ℤ)^(2*e) ∣ norm u v ↔ _
  constructor
  · exact descend hp inert e u v
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨norm a b, ?_⟩
    rw [ha,hb,scale,show 2*e = e+e by omega,pow_add,pow_two]

end Erdos132.EisensteinInert
#print axioms Erdos132.EisensteinInert.prime_dvd_coordinates
#print axioms Erdos132.EisensteinInert.prime_power_iff
