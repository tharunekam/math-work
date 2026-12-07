import NineGramPencil

namespace Erdos132.NinePencilSpectra23
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern559 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x514b65a2d88db0a16170ab0c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((5:ℝ) + (-4:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((-1:ℝ) + (5:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((2:ℝ) + (-1:ℝ)*t) / (3:ℝ) ∧ ((-8:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,3,7,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨2,3,7,8,6⟩ : Frame) (by decide)
  change v 4+v 4-v 2-v 4 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨2,3,7,8,7⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 2 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨4,5,6,7,0⟩ : Frame) (by decide)
  change v 3+v 4-v 1-v 4 = v 8+v 0-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((5:ℝ) + (-4:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (5:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((-1:ℝ) + (5:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (-1:ℝ)*v 0+(5:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((2:ℝ) + (-1:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (2:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2] at raw0
  have homo0 : (v 0)^3*((-128:ℝ) + (624:ℝ)*t + (-672:ℝ)*t^2 + (196:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have raw1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at raw1
  unfold cofactor at raw1
  simp only [zero,c1,c2,c3,c4] at raw1
  have homo1 : (v 0)^3*((160:ℝ) + (-492:ℝ)*t + (588:ℝ)*t^2 + (-245:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw1
  have m1 := (mul_eq_zero.mp homo1).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-8:ℝ) + (7:ℝ)*t)=0 := by
    linear_combination ((-11/144:ℝ) + (35/576:ℝ)*t)*m0 + ((-1/9:ℝ) + (7/144:ℝ)*t)*m1
  have product : (((-8:ℝ) + (7:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern564 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6eb4ea6ab42d604a2c21a014688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ) + (-1:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ ((-13:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos2 : 0 < v 2 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,4,3,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨2,4,3,8,1⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 0 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨2,4,3,8,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨2,4,3,8,6⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 3 = v 8+v 4-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ) + (-1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (3:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (-3:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : (((2:ℝ)*t)-((2:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 1 (by decide) 0 (by decide) (by decide)
    linear_combination c1-c0+(v 0/(2:ℝ))*vanishes
  have nz1 : ((3:ℝ) + (-1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos2)
    linear_combination c2+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3,c5] at raw0
  have homo0 : (v 0)^3*((-78:ℝ) + (146:ℝ)*t + (-82:ℝ)*t^2 + (14:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-39:ℝ) + (73:ℝ)*t + (-41:ℝ)*t^2 + (7:ℝ)*t^3)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((((-13:ℝ) + (7:ℝ)*t))^1*((((2:ℝ)*t)-((2:ℝ))))^1)*(((3:ℝ) + (-1:ℝ)*t))^1)=0 := by
    linear_combination (-2:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

theorem pattern573 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9044e48e4a44b1010b88b8d4688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ)) / (3:ℝ) ∧ v 3 = v 0 * ((4:ℝ) + (-3:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ v 5 = v 0 * ((4:ℝ)) / (3:ℝ) ∧ ((1:ℝ) + (-12:ℝ)*t + (9:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,5,8,2⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 4 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨0,1,5,8,3⟩ : Frame) (by decide)
  change v 2+v 1-v 1-v 4 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,1,5,8,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨2,4,6,8,3⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 4 = v 8+v 0-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (2:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ) + (-3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (4:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (4:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have nz0 : ((3:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(3:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2] at raw0
  have homo0 : (v 0)^3*((-18:ℝ)*t + (216:ℝ)*t^2 + (-162:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ)*t + (-12:ℝ)*t^2 + (9:ℝ)*t^3)=0 := by
    linear_combination ((-1/18:ℝ))*m0
  have product : ((((1:ℝ) + (-12:ℝ)*t + (9:ℝ)*t^2))^1*(((3:ℝ)*t))^1)=0 := by
    linear_combination (3:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern580 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x1244e211c0ab92a6036a2154688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((-4:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ ((-13:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos2 : 0 < v 2 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,7,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨0,7,1,8,2⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 3 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨0,7,1,8,3⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨0,7,1,8,4⟩ : Frame) (by decide)
  change v 3+v 2-v 2-v 4 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (-2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (-3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((-4:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (-4:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : ((-2:ℝ) + (1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos2)
    linear_combination c2+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4,c3] at raw0
  have homo0 : (v 0)^3*((52:ℝ) + (-38:ℝ)*t + (6:ℝ)*t^2)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((26:ℝ) + (-19:ℝ)*t + (3:ℝ)*t^2)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : ((((-13:ℝ) + (3:ℝ)*t))^1*(((-2:ℝ) + (1:ℝ)*t))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern583 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e34db4987636250d570a754688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-4:ℝ) + (4:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((1:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((2:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (4:ℝ) ∧ ((16:ℝ) + (-16:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,7,4,8,1⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 3 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨0,7,4,8,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 3 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨0,7,4,8,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨0,7,4,8,5⟩ : Frame) (by decide)
  change v 4+v 2-v 2-v 3 = v 8+v 5-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-4:ℝ) + (4:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (-4:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (0:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : ((4:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3,c4,c5] at raw0
  have homo0 : (v 0)^3*((-128:ℝ)*t + (128:ℝ)*t^2 + (-8:ℝ)*t^3)=0 := by
    linear_combination (4:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((16:ℝ)*t + (-16:ℝ)*t^2 + (1:ℝ)*t^3)=0 := by
    linear_combination ((-1/8:ℝ))*m0
  have product : ((((16:ℝ) + (-16:ℝ)*t + (1:ℝ)*t^2))^1*(((4:ℝ)*t))^1)=0 := by
    linear_combination (4:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

end Erdos132.NinePencilSpectra23
#print axioms Erdos132.NinePencilSpectra23.pattern559
#print axioms Erdos132.NinePencilSpectra23.pattern564
#print axioms Erdos132.NinePencilSpectra23.pattern573
#print axioms Erdos132.NinePencilSpectra23.pattern580
#print axioms Erdos132.NinePencilSpectra23.pattern583
