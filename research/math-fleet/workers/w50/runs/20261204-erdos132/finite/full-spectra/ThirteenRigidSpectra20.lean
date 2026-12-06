import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra20

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit271 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23640112121135385154115456966762986061354077145136156403961784754610696 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,3,5⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,3,6⟩ : Rhombus) (by decide)
  change v 3+v 4-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,12,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h4
  have h5 := row real (⟨3,8,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 0-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

private theorem orbit272 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2868340246470923848665207252348803972595865100594579987851934423389192 f v) :
    Agrees v [13,3,7,9,4,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,2,5,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨1,4,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 4 at h1
  have h2 := row real (⟨1,12,6,10,6⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 0+v 2-v 2-v 5 at h2
  have h3 := row real (⟨2,6,9,12,2⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 2-v 4-v 2 at h3
  have h4 := row real (⟨2,8,5,10,2⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 3-v 1-v 5 at h4
  have h5 := row real (⟨2,6,9,12,9⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 1 = v 1+v 2-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h2 + (1:ℝ)*h3 + (-3:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-13:ℝ)*h1 + (7:ℝ)*h2 + (11:ℝ)*h3 + (-7:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h2 + (10:ℝ)*h3 + (-4:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (12:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit273 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18240972078378204005304772817781916846703800162617874184092407374128136 f v) :
    Agrees v [3,13,7,4,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 6 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,9,1,3,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,8,6,12,2⟩ : Rhombus) (by decide)
  change v 1+v 0-v 2-v 1 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,9,1,3,5⟩ : Rhombus) (by decide)
  change v 2+v 5-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,3,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 6-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨2,11,4,9,1⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 0 = v 1+v 5-v 2-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4

private theorem orbit274 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4007770614851475085462584220608745601300856079252862916844166554166280 f v) :
    Agrees v [7,13,3,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,7,4,5,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,4,6,12,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,7,4,5,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 6-v 2 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨1,2,8,11,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 1-v 0-v 6 at h4
  have h5 := row real (⟨3,6,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-7:ℝ)*h1 + (13:ℝ)*h2 + (-7:ℝ)*h3 + (-7:ℝ)*h4 + (13:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-7:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (12:ℝ)*h2 + (-7:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit275 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3951587742780929538979094469636728864245733458376241631317259053016072 f v) :
    Agrees v [3,12,4,1,7,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,4,5,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,11,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,9,1,3,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 6 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,3,6,11,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨0,9,1,3,4⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 4 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨2,8,7,10,2⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-9:ℝ)*h3 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2

private theorem orbit276 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23640010110395309432694865881310431498149753206450912888183954395444232 f v) :
    Agrees v [3,9,7,4,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,3,7,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 3 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨0,9,1,3,2⟩ : Rhombus) (by decide)
  change v 1+v 0-v 0-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,3,5⟩ : Rhombus) (by decide)
  change v 3+v 4-v 2-v 4 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,2,8,11,3⟩ : Rhombus) (by decide)
  change v 1+v 6-v 2-v 5 = v 0+v 1-v 3-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h3

private theorem orbit277 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17708716737018571318356950817720241609371905199121740616038040342705160 f v) :
    Agrees v [3,9,7,4,1,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,8,5,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 5 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,3,7,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 3 = v 8+v 0-v 4-v 4 at h3
  have h4 := row real (⟨0,8,5,10,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 2-v 4 = v 8+v 3-v 3-v 3 at h4
  have h5 := row real (⟨1,2,8,11,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 6 = v 0+v 1-v 3-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-3:ℝ)*h2 + (-9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit278 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3473020547287293266915658192573104745110903332386975143179709995627528 f v) :
    Agrees v [3,9,7,4,1,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,8,5,11,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 5 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,3,7,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 3 = v 8+v 0-v 4-v 4 at h3
  have h4 := row real (⟨0,8,5,11,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 2-v 4 = v 8+v 3-v 3-v 3 at h4
  have h5 := row real (⟨1,7,6,10,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 6 = v 0+v 4-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-3:ℝ)*h2 + (-9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-6:ℝ)*h3 + (-6:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit279 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12994960942911309072301782765747046004764585993586281063118030254486536 f v) :
    Agrees v [7,9,4,1,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,10,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 4 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,8,4,11,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 5 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,5,6,10,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 2-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,5,6,10,8⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨4,6,7,10,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 3-v 6 = v 2+v 3-v 0-v 3 at h4
  have h5 := row real (⟨1,7,2,8,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 0-v 2 = v 0+v 0-v 1-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h2 + (-3/2:ℝ)*h3 + (7/2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-7:ℝ)*h1 + (-9:ℝ)*h2 + (12:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (-7:ℝ)*h4

private theorem orbit280 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 20922656344328709585802403648193680397756220080304204145052171339150344 f v) :
    Agrees v [7,9,4,1,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,11,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 4 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,5,6,11,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 2-v 0 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,5,6,11,8⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨4,6,7,11,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 3-v 6 = v 2+v 3-v 0-v 3 at h3
  have h4 := row real (⟨1,7,2,8,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 0-v 2 = v 0+v 0-v 1-v 2 at h4
  have h5 := row real (⟨1,4,6,7,11⟩ : Rhombus) (by decide)
  change v 5+v 4-v 4-v 1 = v 0+v 2-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (7/2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (-11/2:ℝ)*h1 + (3/2:ℝ)*h2 + (7/2:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-7:ℝ)*h3

def profiles : List (ℕ × List ℕ) := [
  (23640112121135385154115456966762986061354077145136156403961784754610696, [3,9,4,7,1,13,12]),
  (2868340246470923848665207252348803972595865100594579987851934423389192, [13,3,7,9,4,12,1]),
  (18240972078378204005304772817781916846703800162617874184092407374128136, [3,13,7,4,9,1,12]),
  (4007770614851475085462584220608745601300856079252862916844166554166280, [7,13,3,1,9,4,12]),
  (3951587742780929538979094469636728864245733458376241631317259053016072, [3,12,4,1,7,13,9]),
  (23640010110395309432694865881310431498149753206450912888183954395444232, [3,9,7,4,1,13,12]),
  (17708716737018571318356950817720241609371905199121740616038040342705160, [3,9,7,4,1,12,13]),
  (3473020547287293266915658192573104745110903332386975143179709995627528, [3,9,7,4,1,12,13]),
  (12994960942911309072301782765747046004764585993586281063118030254486536, [7,9,4,1,3,12,13]),
  (20922656344328709585802403648193680397756220080304204145052171339150344, [7,9,4,1,3,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit271 f v real
  · exact orbit272 f v real
  · exact orbit273 f v real
  · exact orbit274 f v real
  · exact orbit275 f v real
  · exact orbit276 f v real
  · exact orbit277 f v real
  · exact orbit278 f v real
  · exact orbit279 f v real
  · exact orbit280 f v real

end Erdos132.ThirteenRigidSpectra20
#print axioms Erdos132.ThirteenRigidSpectra20.calibrated
