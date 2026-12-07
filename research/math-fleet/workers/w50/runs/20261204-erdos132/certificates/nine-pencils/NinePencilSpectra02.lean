import NineGramPencil

namespace Erdos132.NinePencilSpectra02
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern055 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x25b264261861864a4c9648da240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-1:ℝ) + (6:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((2:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (-2:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((2:ℝ) + (-4:ℝ)*t) / (1:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (13:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,5,3,4,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 5 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,5,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 2-v 1-v 1 at h1
  have h2 := row real (⟨0,5,3,4,6⟩ : Frame) (by decide)
  change v 3+v 1-v 4-v 1 = v 8+v 2-v 1-v 1 at h2
  have h3 := row real (⟨1,4,2,3,0⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 1 = v 8+v 5-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-1:ℝ) + (6:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (-1:ℝ)*v 0+(6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (0:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ) + (-2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (1:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((2:ℝ) + (-4:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (2:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : (((2:ℝ)*t)-((1:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 3 (by decide) 0 (by decide) (by decide)
    linear_combination c3-c0+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 4) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c4,c1,c5] at raw0
  have homo0 : (v 0)^3*((-2:ℝ) + (20:ℝ)*t + (-58:ℝ)*t^2 + (52:ℝ)*t^3)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ) + (10:ℝ)*t + (-29:ℝ)*t^2 + (26:ℝ)*t^3)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : ((((1:ℝ) + (-8:ℝ)*t + (13:ℝ)*t^2))^1*((((2:ℝ)*t)-((1:ℝ))))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern067 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xad71a80b05a2636d4860299440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,5,8,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,3,5,8,2⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,3,5,8,4⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,3,5,8,5⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (1:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c3] at raw0
  have homo0 : (v 0)^3*((6:ℝ)*t + (-8:ℝ)*t^2)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-3:ℝ)*t + (4:ℝ)*t^2)=0 := by
    linear_combination ((-1/2:ℝ))*m0
  have product : ((((-3:ℝ) + (4:ℝ)*t))^1*(((1:ℝ)*t))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern072 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb5d569a2a165a5956a4d8b19440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((4:ℝ) + (-3:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((2:ℝ)) / (3:ℝ) ∧ v 4 = v 0 * ((4:ℝ)) / (3:ℝ) ∧ v 5 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ ((1:ℝ) + (-12:ℝ)*t + (9:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,2,7,8,0⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨1,2,7,8,3⟩ : Frame) (by decide)
  change v 3+v 2-v 2-v 5 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨1,2,7,8,6⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 5 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨1,2,7,8,7⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((4:ℝ) + (-3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (4:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (2:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (4:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2] at raw0
  have homo0 : (v 0)^3*((-18:ℝ) + (216:ℝ)*t + (-162:ℝ)*t^2)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-12:ℝ)*t + (9:ℝ)*t^2)=0 := by
    linear_combination ((-1/18:ℝ))*m0
  have product : (((1:ℝ) + (-12:ℝ)*t + (9:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern076 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb55aeba9534aad949d2e264a440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) ∧ v 3 = v 0 * ((4:ℝ)*t) / (7:ℝ) ∧ v 4 = v 0 * ((9:ℝ)*t) / (7:ℝ) ∧ v 5 = v 0 * ((1:ℝ)*t) / (7:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,3,2,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 3 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨1,3,2,8,2⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨1,3,2,8,4⟩ : Frame) (by decide)
  change v 3+v 1-v 1-v 5 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨3,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 2-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((9:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (0:ℝ)*v 0+(9:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 5 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : ((7:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(7:ℝ))*vanishes
  have nz1 : (((1:ℝ)*t)-((7:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 5 (by decide) 0 (by decide) (by decide)
    linear_combination c5-c0+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c2,c1,c4] at raw0
  have homo0 : (v 0)^3*((-294:ℝ)*t + (588:ℝ)*t^2 + (-78:ℝ)*t^3)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((49:ℝ)*t + (-98:ℝ)*t^2 + (13:ℝ)*t^3)=0 := by
    linear_combination ((-1/6:ℝ))*m0
  have product : (((((-7:ℝ) + (13:ℝ)*t))^1*(((7:ℝ)*t))^1)*((((1:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (7:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

theorem pattern086 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db09d0db96bb630d270171a440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 2 = v 0*t ∧ v 1 = v 0 * ((4:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ v 4 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 2/v 0
  have norm : v 2 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,2,4⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 3 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,7,6,8,1⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 3 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨0,7,6,8,4⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 3 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 1 = (4:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c2 : v 2 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c3 : v 3 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (1:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (3:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (4:ℝ)*v 0+(-2:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have raw0 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4,c3] at raw0
  have homo0 : (v 0)^3*((-8:ℝ) + (64:ℝ)*t + (-32:ℝ)*t^2)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2)=0 := by
    linear_combination ((-1/8:ℝ))*m0
  have product : (((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c1,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

end Erdos132.NinePencilSpectra02
#print axioms Erdos132.NinePencilSpectra02.pattern055
#print axioms Erdos132.NinePencilSpectra02.pattern067
#print axioms Erdos132.NinePencilSpectra02.pattern072
#print axioms Erdos132.NinePencilSpectra02.pattern076
#print axioms Erdos132.NinePencilSpectra02.pattern086
