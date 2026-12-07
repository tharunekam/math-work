import NineGramPencil

namespace Erdos132.NinePencilSpectra14
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern346 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4ed6c5ae875542b8ad1192d0488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((4:ℝ) + (-1:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (3:ℝ) ∧ ((-13:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos2 : 0 < v 2 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,4,6,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 3 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,4,6,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 2 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,4,6,7,3⟩ : Frame) (by decide)
  change v 3+v 2-v 3-v 0 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨1,4,6,7,6⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ) + (-1:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (4:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (-3:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have nz0 : (((3:ℝ)*t)-((3:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 1 (by decide) 0 (by decide) (by decide)
    linear_combination c1-c0+(v 0/(3:ℝ))*vanishes
  have nz1 : ((2:ℝ) + (1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos2)
    linear_combination c2+(v 0/(3:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3,c4] at raw0
  have homo0 : (v 0)^3*((-156:ℝ) + (126:ℝ)*t + (54:ℝ)*t^2 + (-24:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((26:ℝ) + (-21:ℝ)*t + (-9:ℝ)*t^2 + (4:ℝ)*t^3)=0 := by
    linear_combination ((-1/6:ℝ))*m0
  have product : (((((-13:ℝ) + (4:ℝ)*t))^1*((((3:ℝ)*t)-((3:ℝ))))^1)*(((2:ℝ) + (1:ℝ)*t))^1)=0 := by
    linear_combination (3:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

theorem pattern352 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4ca6d371a15b41d8d944a6c9488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ) + (-4:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((4:ℝ) + (-5:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((5:ℝ) + (-6:ℝ)*t) / (1:ℝ) ∧ ((1:ℝ) + (-5:ℝ)*t + (5:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,7,8,2⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,7,8,7⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 2 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨2,6,5,8,3⟩ : Frame) (by decide)
  change v 4+v 0-v 5-v 3 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨4,5,6,7,0⟩ : Frame) (by decide)
  change v 2+v 1-v 1-v 3 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ) + (-4:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (3:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ) + (-5:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (4:ℝ)*v 0+(-5:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((5:ℝ) + (-6:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (5:ℝ)*v 0+(-6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : (((1:ℝ)*t)-((1:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 1 (by decide) 0 (by decide) (by decide)
    linear_combination c1-c0+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4] at raw0
  have homo0 : (v 0)^3*((-10:ℝ) + (60:ℝ)*t + (-100:ℝ)*t^2 + (50:ℝ)*t^3)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ) + (6:ℝ)*t + (-10:ℝ)*t^2 + (5:ℝ)*t^3)=0 := by
    linear_combination ((1/10:ℝ))*m0
  have product : ((((1:ℝ) + (-5:ℝ)*t + (5:ℝ)*t^2))^1*((((1:ℝ)*t)-((1:ℝ))))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern353 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb418cb85941345021344a0d1488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (-3:ℝ)*t) / (1:ℝ) ∧ ((-1:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,4,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 3 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,3,4,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 1 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,3,4,6,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 4 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,3,4,6,8⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 5 = v 8+v 2-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (2:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (3:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (-3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (4:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : (((1:ℝ)*t)-((1:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 1 (by decide) 0 (by decide) (by decide)
    linear_combination c1-c0+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2] at raw0
  have homo0 : (v 0)^3*((-2:ℝ) + (12:ℝ)*t + (-18:ℝ)*t^2 + (8:ℝ)*t^3)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ) + (6:ℝ)*t + (-9:ℝ)*t^2 + (4:ℝ)*t^3)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : ((((-1:ℝ) + (4:ℝ)*t))^1*((((1:ℝ)*t)-((1:ℝ))))^2)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 2 nz0)) product

theorem pattern357 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x71295c3219550a9a6da946d9488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((-1:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((-2:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ ((-7:ℝ) + (9:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,3,4,2⟩ : Frame) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,3,4,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,3,4,5⟩ : Frame) (by decide)
  change v 1+v 5-v 5-v 4 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨0,1,3,4,6⟩ : Frame) (by decide)
  change v 3+v 5-v 4-v 1 = v 8+v 0-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (2:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((-1:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (-1:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((-2:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (-2:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c5] at raw0
  have homo0 : (v 0)^3*((-14:ℝ) + (18:ℝ)*t)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-7:ℝ) + (9:ℝ)*t)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((-7:ℝ) + (9:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern361 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xc96120004a0123b1c64c69a488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-2:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((2:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((9:ℝ)) / (3:ℝ) ∧ ((-31:ℝ) + (27:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,3,7,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 3 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨2,3,7,8,4⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 2 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,3,7,8,5⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 1 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨2,3,7,8,7⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-2:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (-2:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (-3:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (2:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((9:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (9:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c5] at raw0
  have homo0 : (v 0)^3*((-744:ℝ) + (648:ℝ)*t)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-31:ℝ) + (27:ℝ)*t)=0 := by
    linear_combination ((1/24:ℝ))*m0
  have product : (((-31:ℝ) + (27:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

end Erdos132.NinePencilSpectra14
#print axioms Erdos132.NinePencilSpectra14.pattern346
#print axioms Erdos132.NinePencilSpectra14.pattern352
#print axioms Erdos132.NinePencilSpectra14.pattern353
#print axioms Erdos132.NinePencilSpectra14.pattern357
#print axioms Erdos132.NinePencilSpectra14.pattern361
