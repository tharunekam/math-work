import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra16

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit228 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11729306998781396131374502738816680914053902842262894867285310362989632 f v) :
    Agrees v [3,12,9,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,4,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 0-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,2,5⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,1,2,7⟩ : Rhombus) (by decide)
  change v 4+v 6-v 4-v 3 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,7,9,10,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4

private theorem orbit229 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11704663934282025346063925526617346790809683314983787845055901785502784 f v) :
    Agrees v [3,12,9,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,4,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 0-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,2,5⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,1,2,7⟩ : Rhombus) (by decide)
  change v 4+v 6-v 4-v 3 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,9,7,10,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4

private theorem orbit230 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3967159227953895053560685822980159311903238930964181303803625541317696 f v) :
    Agrees v [3,12,9,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,4,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 0-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,2,5⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,1,2,7⟩ : Rhombus) (by decide)
  change v 4+v 6-v 4-v 3 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,9,7,10,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4

private theorem orbit231 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22521185437667973400113121546772416647289074209931701651058963241874496 f v) :
    Agrees v [9,12,1,4,7,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,9,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,1,9,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 5-v 1 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨3,8,7,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 4-v 4-v 6 at h3
  have h4 := row real (⟨4,6,9,12,9⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 5 = v 2+v 3-v 5-v 5 at h4
  have h5 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 4-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-12:ℝ)*h2 + (9:ℝ)*h3 + (9:ℝ)*h4

private theorem orbit232 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 21658467555444208187569820366601466893123349760404363282625050409284672 f v) :
    Agrees v [9,12,1,4,7,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,9,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,12,4,10,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨0,1,9,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 5-v 1 = v 8+v 0-v 5-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 4-v 3-v 5 at h4
  have h5 := row real (⟨2,5,7,11,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 6 = v 0+v 3-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h3
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3 + (-9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3 + (-27:ℝ)*h4 + (-9:ℝ)*h5

private theorem orbit233 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14756717917644591057638150934729585788161380901632278188107799068783680 f v) :
    Agrees v [9,12,1,4,7,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,9,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,12,4,10,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨0,1,9,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 5-v 1 = v 8+v 0-v 5-v 5 at h3
  have h4 := row real (⟨3,8,7,11,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 4-v 4-v 6 at h4
  have h5 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 4-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h3
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h2 + (-9:ℝ)*h3 + (9:ℝ)*h4

private theorem orbit234 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3959272444700898317862809867940281896102222363451883196472411519300672 f v) :
    Agrees v [9,12,1,4,7,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨1,2,3,9,1⟩ : Rhombus) (by decide)
  change v 8+v 0-v 5-v 5 = v 0+v 0-v 1-v 5 at h1
  have h2 := row real (⟨3,8,7,11,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 4-v 4-v 6 at h2
  have h3 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 4-v 3-v 5 at h3
  have h4 := row real (⟨5,8,7,9,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 3+v 4-v 4-v 5 at h4
  have h5 := row real (⟨1,2,3,9,3⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 0+v 0-v 1-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (5:ℝ)*h1 + (9:ℝ)*h4 + (-2:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-1:ℝ)*h1 + (-9:ℝ)*h3 + (4:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (11:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit235 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3959289718280720190620091380789443353690020630925432371004372595881024 f v) :
    Agrees v [9,12,1,4,7,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨1,2,3,9,1⟩ : Rhombus) (by decide)
  change v 8+v 0-v 5-v 5 = v 0+v 0-v 1-v 5 at h1
  have h2 := row real (⟨3,7,8,11,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 4-v 4-v 6 at h2
  have h3 := row real (⟨4,5,8,10,4⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 2+v 3-v 4-v 2 at h3
  have h4 := row real (⟨4,8,5,12,4⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 2+v 4-v 3-v 4 at h4
  have h5 := row real (⟨4,5,8,10,1⟩ : Rhombus) (by decide)
  change v 3+v 4-v 2-v 6 = v 2+v 3-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (12:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (-6:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (-2:ℝ)*h2 + (4:ℝ)*h3 + (-5:ℝ)*h4 + (-2:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3 + (-2:ℝ)*h4 + (1:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (7:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3 + (-8:ℝ)*h4 + (4:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (-6:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (13:ℝ)*h1 + (10:ℝ)*h2 + (-2:ℝ)*h3 + (-11:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit238 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4752799986551442533382918007364551345697227166988436040527185569264704 f v) :
    Agrees v [13,3,4,7,1,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,12,4,7,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 6-v 2-v 2 at h0
  have h1 := row real (⟨1,5,8,12,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 3-v 3-v 6 at h1
  have h2 := row real (⟨1,9,2,10,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 0+v 1-v 0-v 3 at h2
  have h3 := row real (⟨3,9,6,7,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 4-v 4 = v 1+v 1-v 4-v 2 at h3
  have h4 := row real (⟨1,9,2,10,3⟩ : Rhombus) (by decide)
  change v 3+v 1-v 0-v 4 = v 0+v 1-v 0-v 3 at h4
  have h5 := row real (⟨2,4,5,11,1⟩ : Rhombus) (by decide)
  change v 2+v 3-v 1-v 3 = v 0+v 2-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-8:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (5:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1 + (6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-11:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4 + (13:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h1 + (-6:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4

private theorem orbit239 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19680784612401332460304480070375163990496044633427043688058682408738824 f v) :
    Agrees v [4,1,7,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,10⟩ : Rhombus) (by decide)
  change v 2+v 3-v 2-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,7,2,11,8⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨3,6,7,9,4⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 3 = v 0+v 1-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (11729306998781396131374502738816680914053902842262894867285310362989632, [3,12,9,4,7,13,1]),
  (11704663934282025346063925526617346790809683314983787845055901785502784, [3,12,9,4,7,13,1]),
  (3967159227953895053560685822980159311903238930964181303803625541317696, [3,12,9,4,7,13,1]),
  (22521185437667973400113121546772416647289074209931701651058963241874496, [9,12,1,4,7,3,13]),
  (21658467555444208187569820366601466893123349760404363282625050409284672, [9,12,1,4,7,3,13]),
  (14756717917644591057638150934729585788161380901632278188107799068783680, [9,12,1,4,7,3,13]),
  (3959272444700898317862809867940281896102222363451883196472411519300672, [9,12,1,4,7,3,13]),
  (3959289718280720190620091380789443353690020630925432371004372595881024, [9,12,1,4,7,3,13]),
  (4752799986551442533382918007364551345697227166988436040527185569264704, [13,3,4,7,1,9,12]),
  (19680784612401332460304480070375163990496044633427043688058682408738824, [4,1,7,3,9,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit228 f v real
  · exact orbit229 f v real
  · exact orbit230 f v real
  · exact orbit231 f v real
  · exact orbit232 f v real
  · exact orbit233 f v real
  · exact orbit234 f v real
  · exact orbit235 f v real
  · exact orbit238 f v real
  · exact orbit239 f v real

end Erdos132.ThirteenRigidSpectra16
#print axioms Erdos132.ThirteenRigidSpectra16.calibrated
