import Mathlib

namespace W9061577.QuarticLocal

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def eval {R : Type*} [Ring R] (f : Coeff) (s t : R) : R :=
  (f.a : R)*s^4 + (f.b : R)*s^3*t + (f.c : R)*s^2*t^2 + (f.d : R)*s*t^3 + (f.e : R)*t^4

structure Model where
  form : Coeff
  numerator : Coeff
  k : ℤ

-- The seven rows correspond to j = -24, -29, 38, 54, -64, -27 and -54.
def model : Fin 7 → Model :=
  ![⟨⟨-60, 16, -72, 512, -27⟩, ⟨-6336, 137376, -19908, -25704, 144540⟩, -9⟩,
    ⟨⟨-3104, -3028, -17454, -3298, 7372⟩, ⟨-33825948, -2857080, 188084952, 63832596, 88499793⟩, -174⟩,
    ⟨⟨2533, 4648, 12264, -10352, -9692⟩, ⟨-3827208, 17861064, 43098156, 11944464, 26508192⟩, 57⟩,
    ⟨⟨-7, 64, 144, 400, -668⟩, ⟨34344, 175608, -497988, 2120256, 2108592⟩, 81⟩,
    ⟨⟨-288, -426, -306, -852, -288⟩, ⟨-13383, -447300, -482040, -158472, 122724⟩, -6⟩,
    ⟨⟨-7, -132, -60, -36, -127⟩, ⟨165078, 86508, -191646, -1328724, -192618⟩, -81⟩,
    ⟨⟨148, -160, -432, 392, -211⟩, ⟨992736, -1883088, 4424220, -2510352, -452628⟩, -81⟩]

private abbrev Odd8 (x : ZMod 8) : Prop := x=1 ∨ x=3 ∨ x=5 ∨ x=7
private abbrev Sq8 (x : ZMod 8) : Prop := x=0 ∨ x=1 ∨ x=4

private theorem shiftOdd : ∀ s : ZMod 8, Odd8 (2*s+1) := by decide +kernel
private theorem squareResidue : ∀ s : ZMod 8, Sq8 (s^2) := by decide +kernel

private theorem oddResidue {x : ℤ} (h : Odd x) : Odd8 (x : ZMod 8) := by
  obtain ⟨u, rfl⟩ := h
  push_cast
  exact shiftOdd _

set_option maxHeartbeats 2000000 in
private theorem obstructions : ∀ i : Fin 7, ∀ s t z : ZMod 8,
    (Odd8 s ∨ Odd8 t) → Odd8 z → Sq8 (eval (model i).form s t) →
    eval (model i).numerator s t + ((model i).k : ZMod 8)*z*eval (model i).form s t ≠ 0 := by
  decide +kernel

theorem dyadic (i : Fin 7) (s t z w : ℤ) (hp : Odd s ∨ Odd t) (hz : Odd z)
    (hw : eval (model i).form s t = w^2)
    (hx : eval (model i).numerator s t + (model i).k*z*eval (model i).form s t = 0) : False := by
  have f : eval (model i).form (s : ZMod 8) (t : ZMod 8) = (w : ZMod 8)^2 := by
    simpa [eval] using congrArg (Int.castRingHom (ZMod 8)) hw
  apply obstructions i (s : ZMod 8) (t : ZMod 8) (z : ZMod 8) (hp.imp oddResidue oddResidue) (oddResidue hz)
    (f.symm ▸ squareResidue (w : ZMod 8))
  simpa [eval] using congrArg (Int.castRingHom (ZMod 8)) hx

def form43 : Coeff := ⟨-581, 944, -1596, -1888, 1132⟩
def numerator43 : Coeff := ⟨-98850, -674016, 1092744, -283200, 523896⟩

set_option maxHeartbeats 2000000 in
private theorem noCommon : ∀ s t : ZMod 43,
    (s ≠ 0 ∨ t ≠ 0) → eval form43 s t = 0 → eval numerator43 s t ≠ 0 := by
  decide +kernel

theorem at43 (s t z w : ℤ) (hp : (s : ZMod 43) ≠ 0 ∨ (t : ZMod 43) ≠ 0)
    (hw : 43 * eval form43 s t = w^2) (hx : eval numerator43 s t = 6*z*eval form43 s t) : False := by
  have p : Prime (43 : ℤ) := by norm_num
  have dw : (43 : ℤ) ∣ w^2 := ⟨_, hw.symm⟩
  obtain ⟨u, rfl⟩ := p.dvd_of_dvd_pow dw
  have h : eval form43 s t = 43*u^2 := by nlinarith only [hw]
  have f : eval form43 (s : ZMod 43) (t : ZMod 43) = 0 := by
    simpa [eval] using congrArg (Int.castRingHom (ZMod 43)) h
  apply noCommon (s : ZMod 43) (t : ZMod 43) hp f
  rw [h] at hx
  simpa [eval] using congrArg (Int.castRingHom (ZMod 43)) hx

end W9061577.QuarticLocal
