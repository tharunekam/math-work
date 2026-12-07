import NineGramPencil

namespace Erdos132.NinePencilSpectra12
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern306 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x964323b24aeb90cacc963919288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (-6:ℝ)*t) / (2:ℝ) ∧ ((1:ℝ) + (-10:ℝ)*t + (13:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,7,8,1⟩ : Frame) (by decide)
  change v 0+v 4-v 1-v 3 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,3,7,8,2⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 3 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,3,7,8,5⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 4 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,3,7,8,7⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (3:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (2:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (-6:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (4:ℝ)*v 0+(-6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2,c4,c5] at raw0
  have homo0 : (v 0)^3*((-4:ℝ) + (40:ℝ)*t + (-52:ℝ)*t^2)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-10:ℝ)*t + (13:ℝ)*t^2)=0 := by
    linear_combination ((-1/4:ℝ))*m0
  have product : (((1:ℝ) + (-10:ℝ)*t + (13:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern308 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92c52444a88188220b28a0ca288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((2:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((5:ℝ) + (-4:ℝ)*t) / (1:ℝ) ∧ ((-1:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,7,3,5,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 1 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,7,3,5,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 0 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,7,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,7,3,5,6⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 4 = v 8+v 3-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (3:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (2:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((5:ℝ) + (-4:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (5:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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

theorem pattern313 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9a21b0002d80a1b0b2944da288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ ((-4:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,3,7,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 2 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨2,3,7,8,1⟩ : Frame) (by decide)
  change v 4+v 2-v 1-v 4 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,3,7,8,5⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 2 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨2,3,7,8,7⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c5] at raw0
  have homo0 : (v 0)^3*((-8:ℝ) + (6:ℝ)*t)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-4:ℝ) + (3:ℝ)*t)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((-4:ℝ) + (3:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern316 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x1142240002a00a1a8b29c51a288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((3:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ ((-4:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,3,7,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 2 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨2,3,7,8,1⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 2 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,3,7,8,5⟩ : Frame) (by decide)
  change v 4+v 2-v 1-v 4 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨2,3,7,8,7⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3,c5] at raw0
  have homo0 : (v 0)^3*((-8:ℝ) + (6:ℝ)*t)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-4:ℝ) + (3:ℝ)*t)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((-4:ℝ) + (3:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern317 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d06914d080291b1368d51a288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,7,2,4,1⟩ : Frame) (by decide)
  change v 0+v 2-v 5-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,7,2,4,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,7,2,4,3⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 0 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,7,2,4,6⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 0 = v 8+v 4-v 1-v 1 at h3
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
  have c4 : v 4 = v 0 * ((3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : ((1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c5,c2] at raw0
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

end Erdos132.NinePencilSpectra12
#print axioms Erdos132.NinePencilSpectra12.pattern306
#print axioms Erdos132.NinePencilSpectra12.pattern308
#print axioms Erdos132.NinePencilSpectra12.pattern313
#print axioms Erdos132.NinePencilSpectra12.pattern316
#print axioms Erdos132.NinePencilSpectra12.pattern317
