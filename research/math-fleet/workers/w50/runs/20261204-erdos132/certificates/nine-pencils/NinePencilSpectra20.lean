import NineGramPencil

namespace Erdos132.NinePencilSpectra20
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern457 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248d988b8a4662a6368a68a688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((7:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((3:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((1:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((9:ℝ)*t) / (4:ℝ) ∧ ((-4:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,7,5,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 3 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨2,7,5,8,1⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 1 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨2,7,5,8,3⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 1 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨2,7,5,8,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h3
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
  have c5 : v 5 = v 0 * ((9:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (0:ℝ)*v 0+(9:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : ((4:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(4:ℝ))*vanishes
  have nz1 : (((1:ℝ)*t)-((4:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 0 (by decide) (by decide)
    linear_combination c4-c0+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c5] at raw0
  have homo0 : (v 0)^3*((-288:ℝ)*t + (1008:ℝ)*t^2 + (-234:ℝ)*t^3)=0 := by
    linear_combination (4:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((16:ℝ)*t + (-56:ℝ)*t^2 + (13:ℝ)*t^3)=0 := by
    linear_combination ((-1/18:ℝ))*m0
  have product : (((((-4:ℝ) + (13:ℝ)*t))^1*(((4:ℝ)*t))^1)*((((1:ℝ)*t)-((4:ℝ))))^1)=0 := by
    linear_combination (4:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

theorem pattern466 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x622008d30080d56616d44d2688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 4 = v 0*t ∧ v 1 = v 0 * ((4:ℝ)) / (3:ℝ) ∧ v 2 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ v 3 = v 0 * ((7:ℝ)) / (3:ℝ) ∧ v 5 = v 0 * ((9:ℝ)) / (3:ℝ) ∧ ((-13:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 4/v 0
  have norm : v 4 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,3,5,1⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,8,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 0 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,8,3,5,4⟩ : Frame) (by decide)
  change v 3+v 0-v 1-v 3 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨2,4,7,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 2 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 1 = (4:ℝ)*v 0+(0:ℝ)*v 4 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c2 : v 2 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (1:ℝ)*v 0+(0:ℝ)*v 4 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((7:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (7:ℝ)*v 0+(0:ℝ)*v 4 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c5 : v 5 = v 0 * ((9:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (9:ℝ)*v 0+(0:ℝ)*v 4 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have nz0 : (((3:ℝ)*t)-((7:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 3 (by decide) (by decide)
    linear_combination c4-c3+(v 0/(3:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3] at raw0
  have homo0 : (v 0)^3*((-182:ℝ) + (120:ℝ)*t + (-18:ℝ)*t^2)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((91:ℝ) + (-60:ℝ)*t + (9:ℝ)*t^2)=0 := by
    linear_combination ((-1/2:ℝ))*m0
  have product : ((((-13:ℝ) + (3:ℝ)*t))^1*((((3:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c1,c2,c3,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern467 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6a60295844b402613248112688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (4:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (1:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,3,4,5,0⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 2 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨1,3,4,5,2⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨1,3,4,5,4⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨1,3,4,5,6⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 0 = v 8+v 1-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ) + (4:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (1:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3] at raw0
  have homo0 : (v 0)^3*((6:ℝ)*t^2 + (-2:ℝ)*t^3)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-3:ℝ)*t^2 + (1:ℝ)*t^3)=0 := by
    linear_combination ((-1/2:ℝ))*m0
  have product : ((((-3:ℝ) + (1:ℝ)*t))^1*(((1:ℝ)*t))^2)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 2 nz0)) product

theorem pattern468 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x91c32185a2a189aa5b8a9312688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 5 = v 0*t ∧ v 1 = v 0 * ((3:ℝ)) / (9:ℝ) ∧ v 2 = v 0 * ((7:ℝ)) / (9:ℝ) ∧ v 3 = v 0 * ((4:ℝ)) / (9:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (9:ℝ) ∧ ((-13:ℝ) + (9:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 5/v 0
  have norm : v 5 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 3 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,4⟩ : Frame) (by decide)
  change v 3+v 2-v 2-v 4 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨4,5,6,8,0⟩ : Frame) (by decide)
  change v 3+v 2-v 2-v 1 = v 8+v 1-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((9:ℝ)) / (9:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 1 = (3:ℝ)*v 0+(0:ℝ)*v 5 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c2 : v 2 = v 0 * ((7:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 2 = (7:ℝ)*v 0+(0:ℝ)*v 5 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 3 = (4:ℝ)*v 0+(0:ℝ)*v 5 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 5 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c5 : v 5 = v 0 * ((9:ℝ)*t) / (9:ℝ) := by
    linear_combination norm
  have nz0 : (((9:ℝ)*t)-((1:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 5 (by decide) 4 (by decide) (by decide)
    linear_combination c5-c4+(v 0/(9:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c5] at raw0
  have homo0 : (v 0)^3*((-78:ℝ) + (756:ℝ)*t + (-486:ℝ)*t^2)=0 := by
    linear_combination (9:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((13:ℝ) + (-126:ℝ)*t + (81:ℝ)*t^2)=0 := by
    linear_combination ((-1/6:ℝ))*m0
  have product : ((((-13:ℝ) + (9:ℝ)*t))^1*((((9:ℝ)*t)-((1:ℝ))))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c1,c2,c3,c4,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern479 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x88000170348302985c45991a688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-2:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((6:ℝ)) / (2:ℝ) ∧ ((19:ℝ) + (-4:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,5,6,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 4 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨2,5,6,7,3⟩ : Frame) (by decide)
  change v 4+v 2-v 2-v 3 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,5,6,7,6⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨2,5,6,7,8⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 4 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-2:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (-2:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (-3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((6:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (6:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3,c4] at raw0
  have homo0 : (v 0)^3*((-76:ℝ)*t + (16:ℝ)*t^2 + (-4:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((19:ℝ)*t + (-4:ℝ)*t^2 + (1:ℝ)*t^3)=0 := by
    linear_combination ((-1/4:ℝ))*m0
  have product : ((((19:ℝ) + (-4:ℝ)*t + (1:ℝ)*t^2))^1*(((2:ℝ)*t))^1)=0 := by
    linear_combination (2:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

end Erdos132.NinePencilSpectra20
#print axioms Erdos132.NinePencilSpectra20.pattern457
#print axioms Erdos132.NinePencilSpectra20.pattern466
#print axioms Erdos132.NinePencilSpectra20.pattern467
#print axioms Erdos132.NinePencilSpectra20.pattern468
#print axioms Erdos132.NinePencilSpectra20.pattern479
