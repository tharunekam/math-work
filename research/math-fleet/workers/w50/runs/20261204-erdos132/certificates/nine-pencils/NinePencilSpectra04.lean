import NineGramPencil

namespace Erdos132.NinePencilSpectra04
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern108 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x20005100b2165164a2d029b440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ v 5 = v 0 * ((4:ℝ)) / (1:ℝ) ∧ ((-1:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨3,5,7,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨3,5,7,8,1⟩ : Frame) (by decide)
  change v 2+v 1-v 1-v 1 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨3,5,7,8,4⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 0 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨3,5,7,8,6⟩ : Frame) (by decide)
  change v 5+v 0-v 4-v 0 = v 8+v 4-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (4:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3] at raw0
  have homo0 : (v 0)^3*((-2:ℝ) + (6:ℝ)*t)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ) + (3:ℝ)*t)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((-1:ℝ) + (3:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern120 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24936b319b63a6166b320963440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 2 = v 0*t ∧ v 1 = v 0 * ((1:ℝ)) / (9:ℝ) ∧ v 3 = v 0 * ((4:ℝ)) / (9:ℝ) ∧ v 4 = v 0 * ((7:ℝ)) / (9:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (9:ℝ) ∧ ((-13:ℝ) + (9:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 2/v 0
  have norm : v 2 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,7,5,8,0⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 4 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨1,7,5,8,3⟩ : Frame) (by decide)
  change v 4+v 1-v 5-v 3 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨1,7,5,8,4⟩ : Frame) (by decide)
  change v 4+v 3-v 4-v 5 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨1,7,5,8,5⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((9:ℝ)) / (9:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 1 = (1:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c2 : v 2 = v 0 * ((9:ℝ)*t) / (9:ℝ) := by
    linear_combination norm
  have c3 : v 3 = v 0 * ((4:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 3 = (4:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c4 : v 4 = v 0 * ((7:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 4 = (7:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (9:ℝ) := by
    have lin : (9:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c2,c4,c1,c3] at raw0
  have homo0 : (v 0)^3*((-2106:ℝ) + (1458:ℝ)*t)=0 := by
    linear_combination (9:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-13:ℝ) + (9:ℝ)*t)=0 := by
    linear_combination ((1/162:ℝ))*m0
  have product : (((-13:ℝ) + (9:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c1,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern125 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9048a296404592d40091a11a008 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((6:ℝ)) / (3:ℝ) ∧ v 4 = v 0 * ((1:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((-3:ℝ) + (4:ℝ)*t) / (3:ℝ) ∧ ((9:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,6,1,3,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,6,1,3,2⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 2 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨1,8,4,5,0⟩ : Frame) (by decide)
  change v 0+v 0-v 0-v 2 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨1,8,4,5,2⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 5 = v 8+v 0-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (0:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((6:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (6:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3] at raw0
  have homo0 : (v 0)^3*((-108:ℝ) + (144:ℝ)*t + (-12:ℝ)*t^2)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((9:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2)=0 := by
    linear_combination ((-1/12:ℝ))*m0
  have product : (((9:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern164 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x55245524a55aad56ca8e8ae3408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((7:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((4:ℝ) + (-4:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (4:ℝ) ∧ ((-4:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,7,5,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 5 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨2,7,5,8,1⟩ : Frame) (by decide)
  change v 0+v 1-v 4-v 3 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨2,7,5,8,3⟩ : Frame) (by decide)
  change v 3+v 2-v 5-v 1 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨2,7,5,8,4⟩ : Frame) (by decide)
  change v 5+v 5-v 1-v 2 = v 8+v 5-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((7:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (0:ℝ)*v 0+(7:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ) + (-4:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (4:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : (((1:ℝ)*t)-((4:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 2 (by decide) 0 (by decide) (by decide)
    linear_combination c2-c0+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 5) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c5,c3] at raw0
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

theorem pattern166 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db55d6d3a656a46ab954b23408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((4:ℝ)*t) / (9:ℝ) ∧ v 3 = v 0 * ((1:ℝ)*t) / (9:ℝ) ∧ v 4 = v 0 * ((7:ℝ)*t) / (9:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (9:ℝ) ∧ ((-9:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨4,7,6,8,0⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 5 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨4,7,6,8,1⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 2 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨4,7,6,8,2⟩ : Frame) (by decide)
  change v 4+v 3-v 2-v 5 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨4,8,5,6,3⟩ : Frame) (by decide)
  change v 4+v 2-v 1-v 5 = v 8+v 3-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((9:ℝ)) / (9:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((9:ℝ)*t) / (9:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((4:ℝ)*t) / (9:ℝ) := by
    have lin : (9:ℝ)*v 2 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ)*t) / (9:ℝ) := by
    have lin : (9:ℝ)*v 3 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c4 : v 4 = v 0 * ((7:ℝ)*t) / (9:ℝ) := by
    have lin : (9:ℝ)*v 4 = (0:ℝ)*v 0+(7:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)*t) / (9:ℝ) := by
    have lin : (9:ℝ)*v 5 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(9:ℝ))*lin
  have nz0 : ((9:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(9:ℝ))*vanishes
  have nz1 : (((4:ℝ)*t)-((9:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 2 (by decide) 0 (by decide) (by decide)
    linear_combination c2-c0+(v 0/(9:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3] at raw0
  have homo0 : (v 0)^3*((-648:ℝ)*t + (1224:ℝ)*t^2 + (-416:ℝ)*t^3)=0 := by
    linear_combination (9:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((81:ℝ)*t + (-153:ℝ)*t^2 + (52:ℝ)*t^3)=0 := by
    linear_combination ((-1/8:ℝ))*m0
  have product : (((((-9:ℝ) + (13:ℝ)*t))^1*(((9:ℝ)*t))^1)*((((4:ℝ)*t)-((9:ℝ))))^1)=0 := by
    linear_combination (9:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

end Erdos132.NinePencilSpectra04
#print axioms Erdos132.NinePencilSpectra04.pattern108
#print axioms Erdos132.NinePencilSpectra04.pattern120
#print axioms Erdos132.NinePencilSpectra04.pattern125
#print axioms Erdos132.NinePencilSpectra04.pattern164
#print axioms Erdos132.NinePencilSpectra04.pattern166
