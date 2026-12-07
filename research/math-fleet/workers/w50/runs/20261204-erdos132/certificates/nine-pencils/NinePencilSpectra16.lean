import NineGramPencil

namespace Erdos132.NinePencilSpectra16
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern381 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9218dc3238952a311945845b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((7:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((3:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((1:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (-4:ℝ)*t) / (4:ℝ) ∧ ((-4:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨3,7,6,8,0⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 3+v 3-v 1-v 4 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨3,7,6,8,2⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 5 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨3,7,6,8,4⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 3 = v 8+v 3-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((7:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (0:ℝ)*v 0+(7:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (-4:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (4:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : (((1:ℝ)*t)-((4:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 0 (by decide) (by decide)
    linear_combination c4-c0+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3] at raw0
  have homo0 : (v 0)^3*((-128:ℝ) + (448:ℝ)*t + (-104:ℝ)*t^2)=0 := by
    linear_combination (4:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((16:ℝ) + (-56:ℝ)*t + (13:ℝ)*t^2)=0 := by
    linear_combination ((-1/8:ℝ))*m0
  have product : ((((-4:ℝ) + (13:ℝ)*t))^1*((((1:ℝ)*t)-((4:ℝ))))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern386 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248e382311b41401c4ea11b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((7:ℝ)) / (4:ℝ) ∧ v 3 = v 0 * ((3:ℝ)) / (4:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (4:ℝ) ∧ v 5 = v 0 * ((9:ℝ)) / (4:ℝ) ∧ ((-13:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,3,4,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 4 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨1,3,4,7,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨1,3,4,7,5⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 4 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨3,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((7:ℝ)) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (7:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ)) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c5 : v 5 = v 0 * ((9:ℝ)) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (9:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : (((1:ℝ))-((4:ℝ)*t)) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 1 (by decide) (by decide)
    linear_combination c4-c1+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c5] at raw0
  have homo0 : (v 0)^3*((-234:ℝ) + (1008:ℝ)*t + (-288:ℝ)*t^2)=0 := by
    linear_combination (4:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((13:ℝ) + (-56:ℝ)*t + (16:ℝ)*t^2)=0 := by
    linear_combination ((-1/18:ℝ))*m0
  have product : ((((-13:ℝ) + (4:ℝ)*t))^1*((((1:ℝ))-((4:ℝ)*t)))^1)=0 := by
    linear_combination (-1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern389 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9240e3b2196b9444c496bb1b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-3:ℝ) + (6:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((2:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((1:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((-3:ℝ) + (4:ℝ)*t) / (3:ℝ) ∧ ((9:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,8,5,6,0⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 3 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨1,8,5,6,2⟩ : Frame) (by decide)
  change v 3+v 3-v 0-v 5 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨2,8,4,7,0⟩ : Frame) (by decide)
  change v 1+v 5-v 2-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 5+v 0-v 4-v 3 = v 8+v 1-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-3:ℝ) + (6:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (-3:ℝ)*v 0+(6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (0:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((-3:ℝ) + (4:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (-3:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2,c5] at raw0
  have homo0 : (v 0)^3*((54:ℝ) + (-288:ℝ)*t + (294:ℝ)*t^2 + (-24:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have raw1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 2-v 5)=0 at raw1
  unfold cofactor at raw1
  simp only [zero,c1,c3,c2,c5,c4] at raw1
  have homo1 : (v 0)^3*((-90:ℝ)*t + (120:ℝ)*t^2 + (-10:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw1
  have m1 := (mul_eq_zero.mp homo1).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((9:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2)=0 := by
    linear_combination ((1/6:ℝ))*m0 + ((-2/5:ℝ))*m1
  have product : (((9:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern391 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24936411440a81090446a423488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 2 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨5,6,7,8,1⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 4 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨5,6,7,8,2⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 2 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨5,6,7,8,7⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : ((1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c5,c4] at raw0
  have homo0 : (v 0)^3*((6:ℝ)*t^2 + (-8:ℝ)*t^3)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-3:ℝ)*t^2 + (4:ℝ)*t^3)=0 := by
    linear_combination ((-1/2:ℝ))*m0
  have product : ((((-3:ℝ) + (4:ℝ)*t))^1*(((1:ℝ)*t))^2)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 2 nz0)) product

theorem pattern398 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb55aaaa2d053b40612b62163488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 2 = v 0*t ∧ v 1 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos4 : 0 < v 4 := positive real (i := 0) (j := 6) (by decide)
  let t := v 2/v 0
  have norm : v 2 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,8,4,5,0⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 3 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨1,8,4,5,2⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 0 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨1,8,4,5,3⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 1 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨3,5,7,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 5-v 0 = v 8+v 1-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 1 = (3:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c2 : v 2 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c3 : v 3 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (4:ℝ)*v 0+(-2:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (2:ℝ)*v 0+(2:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (1:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((2:ℝ) + (2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos4)
    linear_combination c4+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4,c3] at raw0
  have homo0 : (v 0)^3*((-4:ℝ) + (28:ℝ)*t + (16:ℝ)*t^2 + (-16:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-7:ℝ)*t + (-4:ℝ)*t^2 + (4:ℝ)*t^3)=0 := by
    linear_combination ((-1/4:ℝ))*m0
  have product : ((((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2))^1*(((2:ℝ) + (2:ℝ)*t))^1)=0 := by
    linear_combination (2:ℝ)*common
  refine ⟨t,norm,c1,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

end Erdos132.NinePencilSpectra16
#print axioms Erdos132.NinePencilSpectra16.pattern381
#print axioms Erdos132.NinePencilSpectra16.pattern386
#print axioms Erdos132.NinePencilSpectra16.pattern389
#print axioms Erdos132.NinePencilSpectra16.pattern391
#print axioms Erdos132.NinePencilSpectra16.pattern398
