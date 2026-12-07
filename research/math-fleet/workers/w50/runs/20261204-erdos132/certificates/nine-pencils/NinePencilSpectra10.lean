import NineGramPencil

namespace Erdos132.NinePencilSpectra10
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern270 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6c34e38c369b7048e33646d2088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 2 = v 0*t ∧ v 1 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((8:ℝ) + (-4:ℝ)*t) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos4 : 0 < v 4 := positive real (i := 1) (j := 2) (by decide)
  let t := v 2/v 0
  have norm : v 2 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,2,7,8,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,2,7,8,3⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,2,7,8,7⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,5,6,8,4⟩ : Frame) (by decide)
  change v 5+v 3-v 4-v 4 = v 8+v 1-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 1 = (3:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c2 : v 2 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c3 : v 3 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (1:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (4:ℝ)*v 0+(-2:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((8:ℝ) + (-4:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (8:ℝ)*v 0+(-4:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((4:ℝ) + (-2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos4)
    linear_combination c4+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2] at raw0
  have homo0 : (v 0)^3*((-24:ℝ) + (204:ℝ)*t + (-192:ℝ)*t^2 + (48:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-2:ℝ) + (17:ℝ)*t + (-16:ℝ)*t^2 + (4:ℝ)*t^3)=0 := by
    linear_combination ((1/12:ℝ))*m0
  have product : ((((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2))^1*(((4:ℝ) + (-2:ℝ)*t))^1)=0 := by
    linear_combination (-2:ℝ)*common
  refine ⟨t,norm,c1,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern276 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8d272402d91b0c055d6ac0c3088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((8:ℝ) + (-3:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ v 4 = v 0 * ((7:ℝ) + (-3:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((13:ℝ) + (-6:ℝ)*t) / (3:ℝ) ∧ ((4:ℝ) + (-21:ℝ)*t + (9:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,5,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 0 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,5,7,3⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 5 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,5,7,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,1,5,7,6⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 2 = v 8+v 0-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((8:ℝ) + (-3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (8:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((7:ℝ) + (-3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (7:ℝ)*v 0+(-3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((13:ℝ) + (-6:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (13:ℝ)*v 0+(-6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c5] at raw0
  have homo0 : (v 0)^3*((-256:ℝ) + (1464:ℝ)*t + (-1206:ℝ)*t^2 + (270:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have raw1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 0-v 3)=0 at raw1
  unfold cofactor at raw1
  simp only [zero,c1,c4,c2,c5,c3] at raw1
  have homo1 : (v 0)^3*((-160:ℝ) + (912:ℝ)*t + (-738:ℝ)*t^2 + (162:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw1
  have m1 := (mul_eq_zero.mp homo1).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((4:ℝ) + (-21:ℝ)*t + (9:ℝ)*t^2)=0 := by
    linear_combination ((3/8:ℝ))*m0 + ((-5/8:ℝ))*m1
  have product : (((4:ℝ) + (-21:ℝ)*t + (9:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern278 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x66392162316115a4d820c20b088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (-2:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,2,6,1⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,8,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,8,2,6,3⟩ : Frame) (by decide)
  change v 2+v 4-v 2-v 0 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,8,2,6,4⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 3 = v 8+v 1-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (-2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2] at raw0
  have homo0 : (v 0)^3*((6:ℝ)*t^2 + (-14:ℝ)*t^3)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-3:ℝ)*t^2 + (7:ℝ)*t^3)=0 := by
    linear_combination ((-1/2:ℝ))*m0
  have product : ((((-3:ℝ) + (7:ℝ)*t))^1*(((1:ℝ)*t))^2)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 2 nz0)) product

theorem pattern279 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6ebadba5972b66c00b0ca0cb088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((1:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((3:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((-2:ℝ) + (4:ℝ)*t) / (2:ℝ) ∧ ((4:ℝ) + (-8:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos2 : 0 < v 2 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,5,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 0-v 1 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,8,5,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 3 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,8,5,7,3⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 1 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨2,4,7,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 0 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (2:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((-2:ℝ) + (4:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (-2:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((2:ℝ) + (2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos2)
    linear_combination c2+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3,c4] at raw0
  have homo0 : (v 0)^3*((-16:ℝ) + (16:ℝ)*t + (28:ℝ)*t^2 + (-4:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((4:ℝ) + (-4:ℝ)*t + (-7:ℝ)*t^2 + (1:ℝ)*t^3)=0 := by
    linear_combination ((-1/4:ℝ))*m0
  have product : ((((4:ℝ) + (-8:ℝ)*t + (1:ℝ)*t^2))^1*(((2:ℝ) + (2:ℝ)*t))^1)=0 := by
    linear_combination (2:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern280 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x80911b924b4305365d2042cb088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ v 3 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ ((-7:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,3,1,4,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,4,2⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 3 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,4,5⟩ : Frame) (by decide)
  change v 3+v 5-v 1-v 4 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,3,1,4,7⟩ : Frame) (by decide)
  change v 3+v 4-v 3-v 3 = v 8+v 2-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (-2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c3] at raw0
  have homo0 : (v 0)^3*((-14:ℝ) + (6:ℝ)*t)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-7:ℝ) + (3:ℝ)*t)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : (((-7:ℝ) + (3:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

end Erdos132.NinePencilSpectra10
#print axioms Erdos132.NinePencilSpectra10.pattern270
#print axioms Erdos132.NinePencilSpectra10.pattern276
#print axioms Erdos132.NinePencilSpectra10.pattern278
#print axioms Erdos132.NinePencilSpectra10.pattern279
#print axioms Erdos132.NinePencilSpectra10.pattern280
