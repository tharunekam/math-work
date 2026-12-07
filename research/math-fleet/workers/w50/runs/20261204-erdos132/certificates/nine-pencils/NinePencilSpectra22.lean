import NineGramPencil

namespace Erdos132.NinePencilSpectra22
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem pattern528 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x35d4494ed26b8aa555a99523688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((7:ℝ)*t) / (3:ℝ) ∧ v 3 = v 0 * ((4:ℝ)*t) / (3:ℝ) ∧ v 4 = v 0 * ((3:ℝ) + (4:ℝ)*t) / (3:ℝ) ∧ v 5 = v 0 * ((1:ℝ)*t) / (3:ℝ) ∧ ((-1:ℝ) + (3:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos1 : 0 < v 1 := positive real (i := 0) (j := 2) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,8,5,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 4 = v 8+v 5-v 5-v 5 at h0
  have h1 := row real (⟨1,8,5,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 2 = v 8+v 5-v 5-v 5 at h1
  have h2 := row real (⟨1,8,5,6,3⟩ : Frame) (by decide)
  change v 3+v 5-v 1-v 1 = v 8+v 5-v 5-v 5 at h2
  have h3 := row real (⟨1,8,5,6,4⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 5-v 5-v 5 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((3:ℝ)) / (3:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((3:ℝ)*t) / (3:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((7:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 2 = (0:ℝ)*v 0+(7:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 3 = (0:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c4 : v 4 = v 0 * ((3:ℝ) + (4:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 4 = (3:ℝ)*v 0+(4:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have c5 : v 5 = v 0 * ((1:ℝ)*t) / (3:ℝ) := by
    have lin : (3:ℝ)*v 5 = (0:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(3:ℝ))*lin
  have nz0 : ((3:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos1)
    linear_combination c1+(v 0/(3:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3] at raw0
  have homo0 : (v 0)^3*((-126:ℝ)*t + (396:ℝ)*t^2 + (-54:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have raw1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 3-v 5)=0 at raw1
  unfold cofactor at raw1
  simp only [zero,c1,c3,c2,c5] at raw1
  have homo1 : (v 0)^3*((-117:ℝ)*t + (333:ℝ)*t^2 + (54:ℝ)*t^3)=0 := by
    linear_combination (3:ℝ)^3*raw1
  have m1 := (mul_eq_zero.mp homo1).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((-1:ℝ)*t + (3:ℝ)*t^2)=0 := by
    linear_combination ((1/243:ℝ))*m0 + ((1/243:ℝ))*m1
  have product : ((((-1:ℝ) + (3:ℝ)*t))^1*(((3:ℝ)*t))^1)=0 := by
    linear_combination (3:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern535 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dd65d24bac3ac506874ca04688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 2 = v 0*t ∧ v 1 = v 0 * ((4:ℝ)) / (7:ℝ) ∧ v 3 = v 0 * ((1:ℝ)) / (7:ℝ) ∧ v 4 = v 0 * ((9:ℝ)) / (7:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (7:ℝ) ∧ ((-13:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 2/v 0
  have norm : v 2 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨1,2,4,7,0⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 0 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,2,4,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,2,4,7,5⟩ : Frame) (by decide)
  change v 3+v 0-v 1-v 3 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 0-v 5 = v 8+v 5-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((4:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 1 = (4:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c2 : v 2 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c3 : v 3 = v 0 * ((1:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (1:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((9:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (9:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 2 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : (((1:ℝ))-((7:ℝ)*t)) ≠ 0 := by
    intro vanishes
    apply distinct 3 (by decide) 2 (by decide) (by decide)
    linear_combination c3-c2+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2] at raw0
  have homo0 : (v 0)^3*((-234:ℝ) + (1764:ℝ)*t + (-882:ℝ)*t^2)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((13:ℝ) + (-98:ℝ)*t + (49:ℝ)*t^2)=0 := by
    linear_combination ((-1/18:ℝ))*m0
  have product : ((((-13:ℝ) + (7:ℝ)*t))^1*((((1:ℝ))-((7:ℝ)*t)))^1)=0 := by
    linear_combination (-1:ℝ)*common
  refine ⟨t,norm,c1,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern536 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x91c6e592495d8026e0a2ca04688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((9:ℝ)) / (7:ℝ) ∧ v 3 = v 0 * ((3:ℝ)) / (7:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (7:ℝ) ∧ v 5 = v 0 * ((4:ℝ)) / (7:ℝ) ∧ ((-12:ℝ) + (7:ℝ)*t) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨3,4,6,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 5 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨3,4,6,8,1⟩ : Frame) (by decide)
  change v 5+v 0-v 0-v 3 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨3,4,6,8,6⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 0 = v 8+v 4-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((7:ℝ)) / (7:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((7:ℝ)*t) / (7:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((9:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 2 = (9:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c3 : v 3 = v 0 * ((3:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 3 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ)) / (7:ℝ) := by
    have lin : (7:ℝ)*v 5 = (4:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(7:ℝ))*lin
  have nz0 : (((3:ℝ))-((7:ℝ)*t)) ≠ 0 := by
    intro vanishes
    apply distinct 3 (by decide) 1 (by decide) (by decide)
    linear_combination c3-c1+(v 0/(7:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c4,c2,c5,c3] at raw0
  have homo0 : (v 0)^3*((-288:ℝ) + (840:ℝ)*t + (-392:ℝ)*t^2)=0 := by
    linear_combination (7:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((36:ℝ) + (-105:ℝ)*t + (49:ℝ)*t^2)=0 := by
    linear_combination ((-1/8:ℝ))*m0
  have product : ((((-12:ℝ) + (7:ℝ)*t))^1*((((3:ℝ))-((7:ℝ)*t)))^1)=0 := by
    linear_combination (-1:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern550 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x5809c10a0c0062a9b92168c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((3:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((6:ℝ)) / (2:ℝ) ∧ v 5 = v 0 * ((4:ℝ) + (2:ℝ)*t) / (2:ℝ) ∧ ((3:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos5 : 0 < v 5 := positive real (i := 2) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨2,5,7,8,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 3 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨2,5,7,8,3⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 1 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨2,5,7,8,4⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨2,5,7,8,7⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((3:ℝ) + (1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (3:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((1:ℝ) + (1:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (1:ℝ)*v 0+(1:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((6:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (6:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((4:ℝ) + (2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (4:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((4:ℝ) + (2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos5)
    linear_combination c5+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c4,c5] at raw0
  have homo0 : (v 0)^3*((-24:ℝ) + (84:ℝ)*t + (40:ℝ)*t^2 + (-4:ℝ)*t^3)=0 := by
    linear_combination (2:ℝ)^3*raw0
  have m0 := (mul_eq_zero.mp homo0).resolve_left (pow_ne_zero _ (ne_of_gt pos0))
  have common : ((6:ℝ) + (-21:ℝ)*t + (-10:ℝ)*t^2 + (1:ℝ)*t^3)=0 := by
    linear_combination ((-1/4:ℝ))*m0
  have product : ((((3:ℝ) + (-12:ℝ)*t + (1:ℝ)*t^2))^1*(((4:ℝ) + (2:ℝ)*t))^1)=0 := by
    linear_combination (2:ℝ)*common
  refine ⟨t,norm,c2,c3,c4,c5,?_⟩
  by_contra bad
  exact (mul_ne_zero (pow_ne_zero 1 bad) (pow_ne_zero 1 nz0)) product

theorem pattern555 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x90c1240e194c84d00c70a10c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ∃ t : ℝ, v 1 = v 0*t ∧ v 2 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) ∧ v 3 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) ∧ v 4 = v 0 * ((1:ℝ)) / (2:ℝ) ∧ v 5 = v 0 * ((3:ℝ)) / (2:ℝ) ∧ ((1:ℝ) + (-8:ℝ)*t + (4:ℝ)*t^2) = 0 := by
  have zero := diagonal real
  have pos0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have pos2 : 0 < v 2 := positive real (i := 0) (j := 3) (by decide)
  let t := v 1/v 0
  have norm : v 1 = v 0*t := by dsimp [t]; field_simp [ne_of_gt pos0]
  have h0 := row real (⟨0,8,5,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 1 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨0,8,5,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 4 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,8,5,7,3⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 1 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨2,4,7,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 0 = v 8+v 5-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  have c0 : v 0 = v 0 * ((2:ℝ)) / (2:ℝ) := by
    ring
  have c1 : v 1 = v 0 * ((2:ℝ)*t) / (2:ℝ) := by
    linear_combination norm
  have c2 : v 2 = v 0 * ((2:ℝ) + (2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 2 = (2:ℝ)*v 0+(2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c3 : v 3 = v 0 * ((4:ℝ) + (-2:ℝ)*t) / (2:ℝ) := by
    have lin : (2:ℝ)*v 3 = (4:ℝ)*v 0+(-2:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c4 : v 4 = v 0 * ((1:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 4 = (1:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have c5 : v 5 = v 0 * ((3:ℝ)) / (2:ℝ) := by
    have lin : (2:ℝ)*v 5 = (3:ℝ)*v 0+(0:ℝ)*v 1 := by linarith only [h0,h1,h2,h3]
    rw [norm] at lin
    linear_combination (1/(2:ℝ))*lin
  have nz0 : ((2:ℝ) + (2:ℝ)*t) ≠ 0 := by
    intro vanishes
    apply (ne_of_gt pos2)
    linear_combination c2+(v 0/(2:ℝ))*vanishes
  have raw0 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at raw0
  unfold cofactor at raw0
  simp only [zero,c1,c2,c3,c4,c5] at raw0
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

end Erdos132.NinePencilSpectra22
#print axioms Erdos132.NinePencilSpectra22.pattern528
#print axioms Erdos132.NinePencilSpectra22.pattern535
#print axioms Erdos132.NinePencilSpectra22.pattern536
#print axioms Erdos132.NinePencilSpectra22.pattern550
#print axioms Erdos132.NinePencilSpectra22.pattern555
