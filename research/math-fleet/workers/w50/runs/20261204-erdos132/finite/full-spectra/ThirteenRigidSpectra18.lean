import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra18

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit250 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23350091455194771849514437028325672796449548589046435308418670843961352 f v) :
    Agrees v [7,3,4,1,12,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,10,5,9,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,8,7,12,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 6 = v 8+v 3-v 3-v 3 at h4
  have h5 := row real (⟨1,3,9,11,5⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 0 = v 0+v 0-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-7:ℝ)*h1 + (-9:ℝ)*h2 + (12:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h2 + (-3/2:ℝ)*h3 + (7/2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-7:ℝ)*h1 + (-8:ℝ)*h2 + (13:ℝ)*h3 + (-7:ℝ)*h4

private theorem orbit251 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16122298255005343628721533876909627024478368031901114920214021012234248 f v) :
    Agrees v [7,3,4,1,12,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,10,5,9,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,8,7,12,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 5 = v 8+v 3-v 3-v 3 at h4
  have h5 := row real (⟨1,7,3,5,11⟩ : Rhombus) (by decide)
  change v 1+v 6-v 4-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-7:ℝ)*h1 + (-9:ℝ)*h2 + (12:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-7:ℝ)*h1 + (-8:ℝ)*h2 + (13:ℝ)*h3 + (-7:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-7:ℝ)*h1 + (-5:ℝ)*h2 + (9:ℝ)*h3 + (7:ℝ)*h5

private theorem orbit252 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 613549445831536545752773634467263617554483838237466563705972191961096 f v) :
    Agrees v [7,3,4,1,12,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,10,5,9,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨1,7,3,5,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 2 at h1
  have h2 := row real (⟨1,11,4,10,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 5-v 0-v 4 at h2
  have h3 := row real (⟨3,7,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 1-v 2 at h3
  have h4 := row real (⟨1,5,7,11,8⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 0+v 2-v 3-v 5 at h4
  have h5 := row real (⟨1,3,9,12,5⟩ : Rhombus) (by decide)
  change v 1+v 6-v 2-v 0 = v 0+v 0-v 2-v 6 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (-1:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-3:ℝ)*h1 + (2:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h2 + (3:ℝ)*h3 + (5:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (1:ℝ)*h1 + (1/2:ℝ)*h2 + (-5/2:ℝ)*h3 + (1/2:ℝ)*h4 + (7/2:ℝ)*h5

private theorem orbit253 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11378889081640270424706165199346712646794649486668488660906488357494792 f v) :
    Agrees v [7,3,4,1,13,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,5,9,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨1,7,3,5,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 2 at h1
  have h2 := row real (⟨1,11,4,10,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 0+v 5-v 0-v 4 at h2
  have h3 := row real (⟨3,7,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 1-v 2 at h3
  have h4 := row real (⟨1,5,7,12,8⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 0+v 2-v 3-v 4 at h4
  have h5 := row real (⟨1,7,3,5,12⟩ : Rhombus) (by decide)
  change v 1+v 6-v 5-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-3:ℝ)*h1 + (-2:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (5:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (4:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit254 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18982580095166581951693776330333964406132234202117976106632390210527240 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,9,5,10,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,12,5,7,11⟩ : Rhombus) (by decide)
  change v 3+v 5-v 0-v 2 = v 0+v 3-v 2-v 3 at h4
  have h5 := row real (⟨1,3,9,11,5⟩ : Rhombus) (by decide)
  change v 1+v 4-v 2-v 0 = v 0+v 0-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h2 + (-3/2:ℝ)*h3 + (7/2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-7:ℝ)*h1 + (-9:ℝ)*h2 + (12:ℝ)*h3

private theorem orbit255 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18550694592370400819702279224415407310818329332453305840482467028181000 f v) :
    Agrees v [7,3,4,1,13,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,9,5,11,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,12,8,10,3⟩ : Rhombus) (by decide)
  change v 0+v 6-v 0-v 4 = v 8+v 3-v 3-v 3 at h4
  have h5 := row real (⟨1,7,3,5,11⟩ : Rhombus) (by decide)
  change v 5+v 1-v 1-v 6 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-7:ℝ)*h1 + (-8:ℝ)*h2 + (13:ℝ)*h3 + (-7:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-7:ℝ)*h1 + (-5:ℝ)*h2 + (9:ℝ)*h3 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-7:ℝ)*h1 + (-9:ℝ)*h2 + (12:ℝ)*h3

private theorem orbit256 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 20867038654413189426387394103690377643875001442782683556859681673355272 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨1,5,7,11,8⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 0+v 2-v 3-v 5 at h3
  have h4 := row real (⟨1,8,6,10,12⟩ : Rhombus) (by decide)
  change v 4+v 3-v 0-v 0 = v 0+v 3-v 1-v 4 at h4
  have h5 := row real (⟨1,7,3,5,11⟩ : Rhombus) (by decide)
  change v 1+v 4-v 6-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (7/2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (-11/2:ℝ)*h1 + (3/2:ℝ)*h2 + (7/2:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit257 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1907416671844100449701255930109480243077788660705051564485165840113672 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,3,5,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 2 at h0
  have h1 := row real (⟨3,7,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 1-v 2 at h1
  have h2 := row real (⟨1,5,7,11,8⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 0+v 2-v 3-v 5 at h2
  have h3 := row real (⟨1,3,9,12,5⟩ : Rhombus) (by decide)
  change v 1+v 4-v 2-v 0 = v 0+v 0-v 2-v 4 at h3
  have h4 := row real (⟨3,7,6,9,1⟩ : Rhombus) (by decide)
  change v 1+v 1-v 2-v 3 = v 0+v 3-v 1-v 2 at h4
  have h5 := row real (⟨1,7,3,5,11⟩ : Rhombus) (by decide)
  change v 1+v 4-v 6-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (5:ℝ)*h1 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (7/2:ℝ)*h3 + (-1/2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (7:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (1:ℝ)*h1 + (7/2:ℝ)*h3 + (1/2:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit258 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8196673317129710076266263522440920399966430062006149462322071833714696 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,3,5,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 2 at h0
  have h1 := row real (⟨3,7,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 1-v 2 at h1
  have h2 := row real (⟨1,5,7,12,8⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 0+v 2-v 3-v 5 at h2
  have h3 := row real (⟨1,8,6,10,11⟩ : Rhombus) (by decide)
  change v 3+v 4-v 0-v 0 = v 0+v 3-v 1-v 4 at h3
  have h4 := row real (⟨3,7,6,9,1⟩ : Rhombus) (by decide)
  change v 1+v 1-v 2-v 3 = v 0+v 3-v 1-v 2 at h4
  have h5 := row real (⟨1,7,3,5,12⟩ : Rhombus) (by decide)
  change v 1+v 4-v 6-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (5:ℝ)*h1 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (7/2:ℝ)*h3 + (-1/2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (7:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (1:ℝ)*h1 + (7/2:ℝ)*h3 + (1/2:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit260 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10625630558930367133596406143660307992007304406462529289805605370634248 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,12,8,11,3⟩ : Rhombus) (by decide)
  change v 0+v 6-v 0-v 5 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,12,5,7,11⟩ : Rhombus) (by decide)
  change v 5+v 3-v 0-v 2 = v 0+v 3-v 2-v 3 at h4
  have h5 := row real (⟨1,8,6,10,12⟩ : Rhombus) (by decide)
  change v 4+v 3-v 0-v 0 = v 0+v 3-v 1-v 4 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (7/2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (7:ℝ)*h3 + (7:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (23350091455194771849514437028325672796449548589046435308418670843961352, [7,3,4,1,12,9,13]),
  (16122298255005343628721533876909627024478368031901114920214021012234248, [7,3,4,1,12,13,9]),
  (613549445831536545752773634467263617554483838237466563705972191961096, [7,3,4,1,12,13,9]),
  (11378889081640270424706165199346712646794649486668488660906488357494792, [7,3,4,1,13,12,9]),
  (18982580095166581951693776330333964406132234202117976106632390210527240, [7,3,4,1,9,13,12]),
  (18550694592370400819702279224415407310818329332453305840482467028181000, [7,3,4,1,13,9,12]),
  (20867038654413189426387394103690377643875001442782683556859681673355272, [7,3,4,1,9,13,12]),
  (1907416671844100449701255930109480243077788660705051564485165840113672, [7,3,4,1,9,13,12]),
  (8196673317129710076266263522440920399966430062006149462322071833714696, [7,3,4,1,9,13,12]),
  (10625630558930367133596406143660307992007304406462529289805605370634248, [7,3,4,1,9,13,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit250 f v real
  · exact orbit251 f v real
  · exact orbit252 f v real
  · exact orbit253 f v real
  · exact orbit254 f v real
  · exact orbit255 f v real
  · exact orbit256 f v real
  · exact orbit257 f v real
  · exact orbit258 f v real
  · exact orbit260 f v real

end Erdos132.ThirteenRigidSpectra18
#print axioms Erdos132.ThirteenRigidSpectra18.calibrated
