import NineGramPencil

namespace Erdos132.NinePencilSpectra11
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern292 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa481c8a201c74109a7636a3088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((-4:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ ((-13:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,6,3,5,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 3 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨2,6,3,5,1⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 3 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,6,3,5,3⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨2,6,3,5,7⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 4 = v 8+v 5-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-3:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (-3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (-2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c2,c4] at raw0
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

theorem pattern299 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x95480889384404806304a440288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ v 4 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ ((-1:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,5,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,5,1,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 2-v 1 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,6,3⟩ : Frame) (by decide)
  change v 2+v 1-v 1-v 4 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,6,8⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 5 = v 8+v 0-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (4:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2] at raw0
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

theorem pattern300 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xac2543b50b65a5916a49c658288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((3:ℝ) + (-1:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((-3:ℝ) + (3:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ ((-13:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,2,7,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 3 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,2,7,8,3⟩ : Frame) (by decide)
  change v 3+v 0-v 0-v 2 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,2,7,8,4⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 0 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨1,2,7,8,7⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ) + (-1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (3:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3] at raw0
  have homo0 : (v 0)^3*((-156:ℝ) + (240:ℝ)*t + (-84:ℝ)*t^2)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((13:ℝ) + (-20:ℝ)*t + (7:ℝ)*t^2)=0 := by
    linear_combination ((-1/12:ℝ))*m0
  have product : ((((-13:ℝ) + (7:ℝ)*t))^1*((((2:ℝ)*t)-((2:ℝ))))^1)=0 := by
    linear_combination (2:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern302 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8110d0062a18253719b22691288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (2:ℝ) ∧ ((-1:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,7,3,6,1⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 1 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,7,3,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 1 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,7,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 5 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,7,3,6,8⟩ : Frame) (by decide)
  change v 3+v 4-v 4-v 0 = v 8+v 2-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (1:ℝ)*v 0+(-1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ) + (-3:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (3:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : (((2:ℝ)*t)-((2:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 1 (by decide) 0 (by decide) (by decide)
    linear_combination c1-c0+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4,c3] at raw0
  have homo0 : (v 0)^3*((-2:ℝ) + (18:ℝ)*t + (-30:ℝ)*t^2 + (14:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ) + (9:ℝ)*t + (-15:ℝ)*t^2 + (7:ℝ)*t^3)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : ((((-1:ℝ) + (7:ℝ)*t))^1*((((2:ℝ)*t)-((2:ℝ))))^2)=0 := by
    linear_combination (4:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 2 nz0)) product

theorem pattern305 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49a8928da863291ae18ad8d9288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)*t) / (7:ℝ) ∧ v 3 = v 0 * ((3:ℝ)*t) / (7:ℝ) ∧ v 4 = v 0 * ((4:ℝ)*t) / (7:ℝ) ∧ v 5 = v 0 * ((9:ℝ)*t) / (7:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,8,5,6,0⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 3 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨2,8,5,6,1⟩ : Frame) (by decide)
  change v 5+v 3-v 4-v 1 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨2,8,5,6,4⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 4 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨2,8,5,6,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c5,c2] at raw0
  have homo0 : (v 0)^3*((-882:ℝ)*t + (2142:ℝ)*t^2 + (-936:ℝ)*t^3)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((49:ℝ)*t + (-119:ℝ)*t^2 + (52:ℝ)*t^3)=0 := by
    linear_combination ((-1/18:ℝ))*m0
  have product : (((((-7:ℝ) + (13:ℝ)*t))^1*(((7:ℝ)*t))^1)*((((4:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (7:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

end Erdos132.NinePencilSpectra11
#print axioms Erdos132.NinePencilSpectra11.pattern292
#print axioms Erdos132.NinePencilSpectra11.pattern299
#print axioms Erdos132.NinePencilSpectra11.pattern300
#print axioms Erdos132.NinePencilSpectra11.pattern302
#print axioms Erdos132.NinePencilSpectra11.pattern305
