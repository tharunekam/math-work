import NineGramPencil

namespace Erdos132.NinePencilSpectra07
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern214 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d36db89a51a8d928b8628ca448 f v)
    (distinct : ∀ i < 5, ∀ j < 5, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) ∧ v 3 = v 0 * ((1:ℝ)*t) / (7:ℝ) ∧ v 4 = v 0 * ((4:ℝ)*t) / (7:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,8,5,6,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 1 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨2,8,5,6,1⟩ : Frame) (by decide)
  change v 2+v 2-v 4-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,8,5,6,3⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h2
  simp only [zero] at h0 h1 h2
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : ((7:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(7:ℝ))*vanishes
  have nz1 : (((1:ℝ)*t)-((7:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 3 (by decide) 0 (by decide) (by decide)
    linear_combination c3-c0+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4] at raw0
  have homo0 : (v 0)^3*((-686:ℝ)*t + (1372:ℝ)*t^2 + (-182:ℝ)*t^3)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((49:ℝ)*t + (-98:ℝ)*t^2 + (13:ℝ)*t^3)=0 := by
    linear_combination ((-1/14:ℝ))*m0
  have product : (((((-7:ℝ) + (13:ℝ)*t))^1*(((7:ℝ)*t))^1)*((((1:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (7:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

theorem pattern218 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6c30db09b42b4e82806e42da448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((6:ℝ) + (2:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((3:ℝ) + (3:ℝ)*t) / (4:ℝ) ∧ ((1:ℝ) + (-14:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 0 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,8,6,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 2 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨1,8,4,5,2⟩ : Frame) (by decide)
  change v 4+v 3-v 0-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,5,6,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 1 = v 8+v 5-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (2:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((6:ℝ) + (2:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (6:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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

theorem pattern220 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4da28a4d0191582cc6ab8da448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((1:ℝ) + (-1:ℝ)*t) / (1:ℝ) ∧ ((-3:ℝ) + (4:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,2,3,1⟩ : Frame) (by decide)
  change v 0+v 3-v 3-v 5 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,8,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,8,2,3,4⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 3 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,8,2,3,6⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 0 = v 8+v 4-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ) + (3:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (1:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3,c5] at raw0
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

theorem pattern221 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49371c69045a419ac94a48da448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)) / (3:ℝ) ∧ v 3 = v 0 * ((-2:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((-1:ℝ) + (3:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((4:ℝ)) / (3:ℝ) ∧ ((-7:ℝ) + (9:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,4,5,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 3 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,4,5,6⟩ : Frame) (by decide)
  change v 3+v 1-v 3-v 4 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨2,6,7,8,3⟩ : Frame) (by decide)
  change v 5+v 2-v 0-v 2 = v 8+v 0-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((-2:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (-2:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((-1:ℝ) + (3:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (-1:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ)) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (4:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 5) (v 1+v 0-v 4) (v 1+v 1-v 5) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c5] at raw0
  have homo0 : (v 0)^3*((-224:ℝ) + (288:ℝ)*t)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-7:ℝ) + (9:ℝ)*t)=0 := by
    linear_combination ((1/32:ℝ))*m0
  have product : (((-7:ℝ) + (9:ℝ)*t))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern229 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6c0adba5d74074534064b303448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 3 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ v 4 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) ∧ ((-7:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,7,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨0,7,1,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 5 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨0,7,1,6,3⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 3 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨0,7,1,6,4⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 5 = v 8+v 4-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((-2:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (-2:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((-1:ℝ) + (1:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (-1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have nz0 : ((1:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(1:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3] at raw0
  have homo0 : (v 0)^3*((-14:ℝ)*t + (6:ℝ)*t^2)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-7:ℝ)*t + (3:ℝ)*t^2)=0 := by
    linear_combination ((1/2:ℝ))*m0
  have product : ((((-7:ℝ) + (3:ℝ)*t))^1*(((1:ℝ)*t))^1)=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

end Erdos132.NinePencilSpectra07
#print axioms Erdos132.NinePencilSpectra07.pattern214
#print axioms Erdos132.NinePencilSpectra07.pattern218
#print axioms Erdos132.NinePencilSpectra07.pattern220
#print axioms Erdos132.NinePencilSpectra07.pattern221
#print axioms Erdos132.NinePencilSpectra07.pattern229
