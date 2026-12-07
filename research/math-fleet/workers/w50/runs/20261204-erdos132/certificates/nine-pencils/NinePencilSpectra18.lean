import NineGramPencil

namespace Erdos132.NinePencilSpectra18
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern426 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x929908924a24108a6084b901688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos3 : 0 < v 3 := positive real (i := 0) (j := 4) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,7,8,1⟩ : Frame) (by decide)
  change v 0+v 1-v 4-v 1 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,3,7,8,2⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,3,7,8,4⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 1 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,3,7,8,7⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (2:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((2:ℝ) + (2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos3)
    linear_combination c3+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2,c5] at raw0
  have homo0 : (v 0)^3*((-4:ℝ) + (28:ℝ)*t + (16:ℝ)*t^2 + (-16:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-7:ℝ)*t + (-4:ℝ)*t^2 + (4:ℝ)*t^3)=0 := by
    linear_combination ((-1/4:ℝ))*m0
  have product : ((((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2))^1*(((2:ℝ) + (2:ℝ)*t))^1)=0 := by
    linear_combination (2:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern429 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2240b1a81b8840a14dc889688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((-4:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ ((-13:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 2-v 4 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨4,6,7,8,2⟩ : Frame) (by decide)
  change v 4+v 2-v 4-v 3 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨4,6,7,8,3⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 3 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨4,6,7,8,7⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (-3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((-4:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (-4:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (-2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3] at raw0
  have homo0 : (v 0)^3*((-26:ℝ) + (6:ℝ)*t)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-13:ℝ) + (3:ℝ)*t)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((-13:ℝ) + (3:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern433 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x824109924b64261164a2c909688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((4:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,7,8,1⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 5 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,3,7,8,4⟩ : Frame) (by decide)
  change v 3+v 4-v 1-v 1 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,3,7,8,5⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,3,7,8,7⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c5] at raw0
  have homo0 : (v 0)^3*((-8:ℝ) + (64:ℝ)*t + (-32:ℝ)*t^2)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2)=0 := by
    linear_combination ((-1/8:ℝ))*m0
  have product : (((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern440 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248a27112e350d0e2443459688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) ∧ v 3 = v 0 * ((4:ℝ)*t) / (7:ℝ) ∧ v 4 = v 0 * ((1:ℝ)*t) / (7:ℝ) ∧ v 5 = v 0 * ((9:ℝ)*t) / (7:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 1-v 2 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨4,7,5,8,1⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 3 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨4,7,5,8,2⟩ : Frame) (by decide)
  change v 5+v 2-v 1-v 3 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨4,7,5,8,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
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
  have c4 : v 4 = v 0 * ((1:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c5 : v 5 = v 0 * ((9:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 5 = (0:ℝ)*v 0+(9:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : (((1:ℝ)*t)-((7:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 0 (by decide) (by decide)
    linear_combination c4-c0+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 0) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2] at raw0
  have homo0 : (v 0)^3*((-686:ℝ) + (1372:ℝ)*t + (-182:ℝ)*t^2)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((49:ℝ) + (-98:ℝ)*t + (13:ℝ)*t^2)=0 := by
    linear_combination ((-1/14:ℝ))*m0
  have product : ((((-7:ℝ) + (13:ℝ)*t))^1*((((1:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern442 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xacc349b6d8cdacc05a71c719688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((4:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ ((-1:ℝ) + (9:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,3,7,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 3 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨2,3,7,8,1⟩ : Frame) (by decide)
  change v 4+v 3-v 3-v 1 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨2,3,7,8,5⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 4 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨2,3,7,8,7⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((4:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (4:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (2:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (1:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3] at raw0
  have homo0 : (v 0)^3*((-18:ℝ) + (162:ℝ)*t)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ) + (9:ℝ)*t)=0 := by
    linear_combination ((1/18:ℝ))*m0
  have product : (((-1:ℝ) + (9:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

end Erdos132.NinePencilSpectra18
#print axioms Erdos132.NinePencilSpectra18.pattern426
#print axioms Erdos132.NinePencilSpectra18.pattern429
#print axioms Erdos132.NinePencilSpectra18.pattern433
#print axioms Erdos132.NinePencilSpectra18.pattern440
#print axioms Erdos132.NinePencilSpectra18.pattern442
