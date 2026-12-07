import NineGramPencil

namespace Erdos132.NinePencilSpectra05
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern168 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x552a2241252a813b63404163408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)) / (7:ℝ) ∧ v 3 = v 0 * ((9:ℝ)) / (7:ℝ) ∧ v 4 = v 0 * ((4:ℝ)) / (7:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (7:ℝ) ∧ ((-13:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨3,4,6,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 5 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨3,4,6,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 4 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨3,4,6,7,2⟩ : Frame) (by decide)
  change v 5+v 3-v 0-v 4 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨3,4,6,7,5⟩ : Frame) (by decide)
  change v 4+v 0-v 0-v 5 = v 8+v 5-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((9:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (9:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (4:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : (((1:ℝ))-((7:ℝ)*t)) ≠ 0 := by
    intro vanishes
    apply distinct 2 (by decide) 1 (by decide) (by decide)
    linear_combination c2-c1+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 0+v 0-v 0) (v 0+v 1-v 5) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c5] at raw0
  have homo0 : (v 0)^3*((-182:ℝ) + (1372:ℝ)*t + (-686:ℝ)*t^2)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((13:ℝ) + (-98:ℝ)*t + (49:ℝ)*t^2)=0 := by
    linear_combination ((-1/14:ℝ))*m0
  have product : ((((-13:ℝ) + (7:ℝ)*t))^1*((((1:ℝ))-((7:ℝ)*t)))^1)=0 := by
    linear_combination (-1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern175 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49a0920122ea2ab25b4a4690048 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((2:ℝ) + (6:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((3:ℝ) + (3:ℝ)*t) / (4:ℝ) ∧ ((1:ℝ) + (-14:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 3 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,8,6,7,2⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 1 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨1,8,4,5,2⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 5 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨2,5,6,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 3 = v 8+v 5-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (2:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ) + (6:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (2:ℝ)*v 0+(6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ) + (3:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (3:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : ((4:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4] at raw0
  have homo0 : (v 0)^3*((-32:ℝ)*t + (448:ℝ)*t^2 + (-32:ℝ)*t^3)=0 := by
    linear_combination (4:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ)*t + (-14:ℝ)*t^2 + (1:ℝ)*t^3)=0 := by
    linear_combination ((-1/32:ℝ))*m0
  have product : ((((1:ℝ) + (-14:ℝ)*t + (1:ℝ)*t^2))^1*(((4:ℝ)*t))^1)=0 := by
    linear_combination (4:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern186 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6236986435620e128901a081248 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((4:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (1:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,2,3,4,1⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 0 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,2,3,4,5⟩ : Frame) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,4,6⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 3 = v 8+v 1-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : ((1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at raw0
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

theorem pattern190 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db69a71a8d28cb28991d8d2248 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) ∧ v 3 = v 0 * ((1:ℝ)*t) / (7:ℝ) ∧ v 4 = v 0 * ((4:ℝ)*t) / (7:ℝ) ∧ v 5 = v 0 * ((9:ℝ)*t) / (7:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,8,4,6,0⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨2,8,4,6,1⟩ : Frame) (by decide)
  change v 5+v 2-v 4-v 1 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,8,4,6,3⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,8,4,6,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c5 : v 5 = v 0 * ((9:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 5 = (0:ℝ)*v 0+(9:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : ((7:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(7:ℝ))*vanishes
  have nz1 : (((4:ℝ)*t)-((7:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 0 (by decide) (by decide)
    linear_combination c4-c0+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c5,c3] at raw0
  have homo0 : (v 0)^3*((-686:ℝ)*t + (1666:ℝ)*t^2 + (-728:ℝ)*t^3)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((49:ℝ)*t + (-119:ℝ)*t^2 + (52:ℝ)*t^3)=0 := by
    linear_combination ((-1/14:ℝ))*m0
  have product : (((((-7:ℝ) + (13:ℝ)*t))^1*(((7:ℝ)*t))^1)*((((4:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (7:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

theorem pattern191 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4523034d308b481b4189c61a248 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,4,2,3,1⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,4,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,4,2,3,5⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 2 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,4,2,3,7⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 3 = v 8+v 1-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 5) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c3,c5] at raw0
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

end Erdos132.NinePencilSpectra05
#print axioms Erdos132.NinePencilSpectra05.pattern168
#print axioms Erdos132.NinePencilSpectra05.pattern175
#print axioms Erdos132.NinePencilSpectra05.pattern186
#print axioms Erdos132.NinePencilSpectra05.pattern190
#print axioms Erdos132.NinePencilSpectra05.pattern191
