import NineRhombus
import CircumcenterSpokes

namespace Erdos132.NineCoreSpectra
open Erdos132.NineRhombus (Site Realizes Frame row diagonal)
open Erdos132.RhombusPolarization (Plane)
open Erdos132.PlanarGram (sqDist gramPolynomial gram_eq_zero)
set_option maxRecDepth 10000

def root5521 : Nat := 0x4924514ca4db44848b4402d0440

theorem linear5521 (f : Site ↪ Plane) (v : Nat → ℝ) (real : Realizes root5521 f v) :
    v 0=7*v 2 ∧ v 1=3*v 2 ∧ v 3=4*v 2 := by
  have z := diagonal real
  have h0 := row real (⟨0,8,4,6,1⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 3 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,8,4,6,2⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 1 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,8,4,6,3⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 2 = v 8+v 1-v 2-v 2 at h2
  constructor <;> try constructor <;> linarith only [z,h0,h1,h2]

def root5523 : Nat := 0x2d26d04422824da44a493492008

theorem linear5523 (f : Site ↪ Plane) (v : Nat → ℝ) (real : Realizes root5523 f v) :
    v 0=4*v 2-v 3 ∧ v 1=2*v 2 := by
  have z := diagonal real
  have h0 := row real (⟨0,1,5,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 3 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,5,6,3⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 1 = v 8+v 0-v 2-v 2 at h1
  constructor <;> linarith only [z,h0,h1]

def root5524 : Nat := 0x6db61a0184db0d301b44a0d3288

theorem linear5524 (f : Site ↪ Plane) (v : Nat → ℝ) (real : Realizes root5524 f v) :
    v 0=3*v 3 ∧ v 1=7*v 3 ∧ v 2=4*v 3 := by
  have z := diagonal real
  have h0 := row real (⟨0,8,5,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,8,5,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,8,5,7,3⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 0-v 3-v 3 at h2
  constructor <;> try constructor <;> linarith only [z,h0,h1,h2]

theorem quadratic5523 (f : Site ↪ Plane) (v : Nat → ℝ) (real : Realizes root5523 f v) :
    (v 3)^2-4*v 2*v 3+(v 2)^2=0 := by
  obtain ⟨h0,h1⟩ := linear5523 f v real
  have e (i j : Site) : sqDist (f i) (f j)=v (Erdos132.NineRhombus.key root5523 i j) := real i j
  have gram := gram_eq_zero (f 0) (f 1) (f 2) (f 7)
  rw [e 0 1,e 0 2,e 0 7,e 1 2,e 1 7,e 2 7] at gram
  change gramPolynomial (v 0) (v 1) (v 2) (v 3) (v 1) (v 2)=0 at gram
  rw [h0,h1] at gram
  have positive : 0<v 2 := by
    have pos := Erdos132.PlanarGram.sqDist_pos (f.injective.ne (by decide : (0 : Site)≠7))
    rw [e 0 7] at pos
    exact pos
  have factor : (v 2)*((v 3)^2-4*v 2*v 3+(v 2)^2)=0 := by
    unfold gramPolynomial at gram
    dsimp only at gram
    linear_combination (-1/4:ℝ)*gram
  exact (mul_eq_zero.mp factor).resolve_left positive.ne'

end Erdos132.NineCoreSpectra
#print axioms Erdos132.NineCoreSpectra.linear5521
#print axioms Erdos132.NineCoreSpectra.linear5523
#print axioms Erdos132.NineCoreSpectra.linear5524
#print axioms Erdos132.NineCoreSpectra.quadratic5523
