import NineGramPencil

namespace Erdos132.NinePencilSpectra00
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern005 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92114d12364825b448200208200 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ)) / (1:ℝ) ∧ v 3 = v 0 * ((2:ℝ)) / (1:ℝ) ∧ v 4 = v 0 * ((2:ℝ)*t) / (1:ℝ) ∧ v 5 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) ∧ ((1:ℝ) + (-4:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,1,2,3,2⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,2,3,4⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 1 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,2,3,8⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 4 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨3,8,4,5,6⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 5 = v 8+v 4-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((1:ℝ)) / (1:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((1:ℝ)*t) / (1:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 2 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ)) / (1:ℝ) := by
    have lin : (1:ℝ)*v 3 = (2:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c4 : v 4 = v 0 * ((2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 4 = (0:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ) + (2:ℝ)*t) / (1:ℝ) := by
    have lin : (1:ℝ)*v 5 = (1:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(1:ℝ))*lin
  have raw0 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3] at raw0
  have homo0 : (v 0)^3*((-2:ℝ) + (8:ℝ)*t + (-2:ℝ)*t^2)=0 := by
    linear_combination (1:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-4:ℝ)*t + (1:ℝ)*t^2)=0 := by
    linear_combination ((-1/2:ℝ))*m0
  have product : (((1:ℝ) + (-4:ℝ)*t + (1:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern007 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4a209205292a8ac12449b291200 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ v 3 = v 0 * ((8:ℝ) + (-4:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 4 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,8,6,7,4⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨1,8,4,5,2⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 5 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨2,5,6,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 5-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((8:ℝ) + (-4:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (8:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c3] at raw0
  have homo0 : (v 0)^3*((-16:ℝ) + (128:ℝ)*t + (-64:ℝ)*t^2)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2)=0 := by
    linear_combination ((-1/16:ℝ))*m0
  have product : (((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2))^1=0 := by
    linear_combination (1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (pow_ne_zero 1 bad) product

theorem pattern016 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d2ddb2b3615286e98c891a200 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((4:ℝ) + (-4:ℝ)*t) / (4:ℝ) ∧ v 3 = v 0 * ((3:ℝ)*t) / (4:ℝ) ∧ v 4 = v 0 * ((7:ℝ)*t) / (4:ℝ) ∧ v 5 = v 0 * ((1:ℝ)*t) / (4:ℝ) ∧ ((-4:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨4,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 3-v 4 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨4,8,6,7,1⟩ : Frame) (by decide)
  change v 3+v 3-v 1-v 5 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨4,8,6,7,2⟩ : Frame) (by decide)
  change v 0+v 1-v 4-v 2 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨4,8,6,7,3⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 3 = v 8+v 3-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((4:ℝ)) / (4:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)*t) / (4:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((4:ℝ) + (-4:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 2 = (4:ℝ)*v 0+(-4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 3 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c4 : v 4 = v 0 * ((7:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 4 = (0:ℝ)*v 0+(7:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ)*t) / (4:ℝ) := by
    have lin : (4:ℝ)*v 5 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(4:ℝ))*lin
  have nz0 : (((1:ℝ)*t)-((4:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 5 (by decide) 0 (by decide) (by decide)
    linear_combination c5-c0+(v 0/(4:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 0-v 1) (v 0+v 0-v 3) (v 0+v 0-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c3] at raw0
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

theorem pattern022 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb5d56d4d1adaa5b8ca2a831a040 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((-2:ℝ) + (5:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((2:ℝ) + (-2:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((6:ℝ) + (-6:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((-3:ℝ) + (6:ℝ)*t) / (3:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,3,4,5,0⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 2 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨2,3,4,5,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 1 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨2,3,4,5,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨2,3,4,5,8⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 5 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((-2:ℝ) + (5:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (-2:ℝ)*v 0+(5:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((2:ℝ) + (-2:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (2:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((6:ℝ) + (-6:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (6:ℝ)*v 0+(-6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((-3:ℝ) + (6:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (-3:ℝ)*v 0+(6:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have nz0 : (((3:ℝ)*t)-((3:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 1 (by decide) 0 (by decide) (by decide)
    linear_combination c1-c0+(v 0/(3:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 5) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c5,c4] at raw0
  have homo0 : (v 0)^3*((-378:ℝ) + (1080:ℝ)*t + (-702:ℝ)*t^2)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((7:ℝ) + (-20:ℝ)*t + (13:ℝ)*t^2)=0 := by
    linear_combination ((-1/54:ℝ))*m0
  have product : ((((-7:ℝ) + (13:ℝ)*t))^1*((((3:ℝ)*t)-((3:ℝ))))^1)=0 := by
    linear_combination (3:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern028 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4925144da90b88c6633548ca240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((1:ℝ)*t) / (7:ℝ) ∧ v 3 = v 0 * ((4:ℝ)*t) / (7:ℝ) ∧ v 4 = v 0 * ((3:ℝ)*t) / (7:ℝ) ∧ v 5 = v 0 * ((9:ℝ)*t) / (7:ℝ) ∧ ((-7:ℝ) + (13:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,4,2,7,0⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 3 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨1,4,2,7,2⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,4,2,7,5⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨4,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 4 = v 8+v 4-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((1:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ)*t) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (0:ℝ)*v 0+(3:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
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
  have nz1 : (((3:ℝ)*t)-((7:ℝ))) ≠ 0 := by
    intro vanishes
    apply distinct 4 (by decide) 0 (by decide) (by decide)
    linear_combination c4-c0+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c4,c1,c2,c3] at raw0
  have homo0 : (v 0)^3*((-294:ℝ)*t + (672:ℝ)*t^2 + (-234:ℝ)*t^3)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((49:ℝ)*t + (-112:ℝ)*t^2 + (39:ℝ)*t^3)=0 := by
    linear_combination ((-1/6:ℝ))*m0
  have product : (((((-7:ℝ) + (13:ℝ)*t))^1*(((7:ℝ)*t))^1)*((((3:ℝ)*t)-((7:ℝ))))^1)=0 := by
    linear_combination (7:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) (pow_ne_zero 1 nz1)) product

end Erdos132.NinePencilSpectra00
#print axioms Erdos132.NinePencilSpectra00.pattern005
#print axioms Erdos132.NinePencilSpectra00.pattern007
#print axioms Erdos132.NinePencilSpectra00.pattern016
#print axioms Erdos132.NinePencilSpectra00.pattern022
#print axioms Erdos132.NinePencilSpectra00.pattern028
