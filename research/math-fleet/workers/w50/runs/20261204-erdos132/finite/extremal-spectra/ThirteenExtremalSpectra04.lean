import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra04

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit135 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7201087348305051040359618975007274238763742754131166627674649195782720 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,5,6,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,7,5,6,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,7,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,7,5,6,8⟩ : Rhombus) (by decide)
  change v 4+v 2-v 5-v 3 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨0,7,5,6,10⟩ : Rhombus) (by decide)
  change v 5+v 2-v 2-v 3 = v 8+v 3-v 2-v 2 at h4
  have h5 := row real (⟨1,11,8,12,4⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 6 = v 0+v 5-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h1 + (-3:ℝ)*h2 + (5:ℝ)*h3 + (-8:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h2 + (2:ℝ)*h3 + (-5:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-21:ℝ)*h0 + (9:ℝ)*h2 + (15:ℝ)*h3 + (-15:ℝ)*h4 + (-9:ℝ)*h5

private theorem orbit137 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5453854691434779670983387860318963963350349254346046973164566501728832 f v) :
    Agrees v [13,4,9,3,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,11,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 1-v 0 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,11,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,5,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 4-v 5-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,5,7,11,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 6 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨0,5,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,3,6,8,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 0+v 1-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (-1:ℝ)*h2 + (9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (-12:ℝ)*h2 + (17:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (-4:ℝ)*h2 + (10:ℝ)*h4 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-5:ℝ)*h1 + (-10:ℝ)*h2 + (12:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-8:ℝ)*h1 + (-16:ℝ)*h2 + (-13:ℝ)*h3 + (27:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit140 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4768872281836152084054064767402898362695875117778275523174330899702336 f v) :
    Agrees v [13,4,9,3,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,7,11,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,6,7,11,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 1-v 0 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 5-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,6,7,11,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 6 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨0,6,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,3,6,8,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 0+v 1-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (-1:ℝ)*h2 + (9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-9:ℝ)*h1 + (-12:ℝ)*h2 + (17:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (-4:ℝ)*h2 + (10:ℝ)*h4 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-1:ℝ)*h1 + (-10:ℝ)*h2 + (12:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (-12:ℝ)*h1 + (-16:ℝ)*h2 + (-13:ℝ)*h3 + (27:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit141 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15338864628480632964506562661277106381215091649127897727434853041644096 f v) :
    Agrees v [13,4,9,3,7,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,3,4,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 3-v 4 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨0,11,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,11,3,4,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 4-v 6 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨0,11,3,4,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 6-v 6 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨0,11,3,4,8⟩ : Rhombus) (by decide)
  change v 4+v 6-v 6-v 3 = v 8+v 5-v 1-v 1 at h4
  have h5 := row real (⟨1,3,6,8,5⟩ : Rhombus) (by decide)
  change v 4+v 4-v 2-v 1 = v 0+v 1-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (9:ℝ)*h1 + (-3:ℝ)*h3 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (4:ℝ)*h1 + (13:ℝ)*h2 + (-10:ℝ)*h3 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (10:ℝ)*h1 + (1:ℝ)*h3 + (-13:ℝ)*h4 + (5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (-2:ℝ)*h3 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (14:ℝ)*h1 + (-9:ℝ)*h3 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (12:ℝ)*h1 + (-4:ℝ)*h3 + (-13:ℝ)*h4 + (6:ℝ)*h5

private theorem orbit144 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4914888956928381296693388451674348299079963586688882186576750468473408 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,7,11,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,4,7,11,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 2-v 6 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,4,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,4,7,11,5⟩ : Rhombus) (by decide)
  change v 2+v 5-v 1-v 2 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨0,4,7,11,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 1-v 5 = v 8+v 1-v 3-v 3 at h4
  have h5 := row real (⟨0,4,7,11,8⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 2 = v 8+v 1-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (14:ℝ)*h2 + (8:ℝ)*h3 + (-6:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (11:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (9:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h2 + (11:ℝ)*h3 + (-5:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (10:ℝ)*h2 + (15:ℝ)*h3 + (-8:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-13:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit145 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13973431037090898188361034344776769463851193272604047011141356570354240 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,7,11,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,4,7,11,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 2-v 6 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,4,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,4,7,11,5⟩ : Rhombus) (by decide)
  change v 2+v 5-v 1-v 2 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨0,4,7,11,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 1-v 5 = v 8+v 1-v 3-v 3 at h4
  have h5 := row real (⟨0,4,7,11,8⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 2 = v 8+v 1-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (14:ℝ)*h2 + (8:ℝ)*h3 + (-6:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (11:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (9:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h2 + (11:ℝ)*h3 + (-5:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (10:ℝ)*h2 + (15:ℝ)*h3 + (-8:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-13:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit148 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10687687536228498578302280890988163259237867367672275283183160133493312 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,3,4,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,8,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,8,3,4,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 5 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,8,3,4,7⟩ : Rhombus) (by decide)
  change v 3+v 5-v 3-v 3 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,9,10,11,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 5-v 5-v 5 at h4
  have h5 := row real (⟨0,9,10,11,10⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 6 = v 8+v 5-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (10:ℝ)*h1 + (-2:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (4:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (12:ℝ)*h1 + (-5:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (17:ℝ)*h1 + (-6:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h1 + (-7:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (27:ℝ)*h1 + (-21:ℝ)*h2 + (-3:ℝ)*h3 + (9:ℝ)*h4 + (-13:ℝ)*h5

private theorem orbit149 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11927843437814519379292756719788221337085467193952695314345441629119040 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,3,4,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,8,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,8,3,4,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 5 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,8,3,4,7⟩ : Rhombus) (by decide)
  change v 3+v 5-v 3-v 3 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,8,3,4,11⟩ : Rhombus) (by decide)
  change v 6+v 1-v 1-v 4 = v 8+v 4-v 1-v 1 at h4
  have h5 := row real (⟨0,11,9,10,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 1-v 0 = v 8+v 6-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (10:ℝ)*h1 + (-2:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (4:ℝ)*h2 + (-7:ℝ)*h3 + (2:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (12:ℝ)*h1 + (-5:ℝ)*h2 + (-14:ℝ)*h3 + (4:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (17:ℝ)*h1 + (-6:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h1 + (-7:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (14:ℝ)*h1 + (-8:ℝ)*h2 + (-12:ℝ)*h3 + (9:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit152 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17472613380793669457034822849981118412561751205269155898489176769536576 f v) :
    Agrees v [3,9,12,4,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 1-v 5-v 4 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,5,6,7,8⟩ : Rhombus) (by decide)
  change v 4+v 5-v 0-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,5,6,7,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 5-v 1 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨1,3,6,10,1⟩ : Rhombus) (by decide)
  change v 8+v 0-v 5-v 5 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨1,3,6,10,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 6 = v 0+v 1-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (12:ℝ)*h2 + (-12:ℝ)*h3 + (8:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit166 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14849471332522033964967875751820844685679772716032842140413480515241024 f v) :
    Agrees v [13,3,7,1,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,12,7,11,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 1-v 0 = v 8+v 6-v 4-v 4 at h0
  have h1 := row real (⟨0,12,7,11,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 1 = v 8+v 6-v 4-v 4 at h1
  have h2 := row real (⟨0,12,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 3-v 2 = v 8+v 6-v 4-v 4 at h2
  have h3 := row real (⟨0,12,7,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 6-v 4-v 4 at h3
  have h4 := row real (⟨1,4,5,7,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 1-v 1 = v 0+v 2-v 0-v 4 at h4
  have h5 := row real (⟨1,4,5,7,3⟩ : Rhombus) (by decide)
  change v 4+v 2-v 2-v 3 = v 0+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h2 + (9:ℝ)*h3 + (-1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-7:ℝ)*h1 + (-2:ℝ)*h2 + (8:ℝ)*h3 + (2:ℝ)*h4 + (-5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (16:ℝ)*h3 + (4:ℝ)*h4 + (-10:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-4:ℝ)*h1 + (-3:ℝ)*h2 + (12:ℝ)*h3 + (3:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (14:ℝ)*h3 + (10:ℝ)*h4 + (-12:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (-12:ℝ)*h1 + (-9:ℝ)*h2 + (23:ℝ)*h3 + (9:ℝ)*h4 + (-3:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (7201087348305051040359618975007274238763742754131166627674649195782720, [9,13,1,3,7,4,12]),
  (5453854691434779670983387860318963963350349254346046973164566501728832, [13,4,9,3,7,1,12]),
  (4768872281836152084054064767402898362695875117778275523174330899702336, [13,4,9,3,7,1,12]),
  (15338864628480632964506562661277106381215091649127897727434853041644096, [13,4,9,3,7,12,1]),
  (4914888956928381296693388451674348299079963586688882186576750468473408, [13,3,7,1,9,4,12]),
  (13973431037090898188361034344776769463851193272604047011141356570354240, [13,3,7,1,9,4,12]),
  (10687687536228498578302280890988163259237867367672275283183160133493312, [13,3,7,1,9,4,12]),
  (11927843437814519379292756719788221337085467193952695314345441629119040, [13,3,7,1,9,4,12]),
  (17472613380793669457034822849981118412561751205269155898489176769536576, [3,9,12,4,7,1,13]),
  (14849471332522033964967875751820844685679772716032842140413480515241024, [13,3,7,1,4,9,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit135 f v real
  · exact orbit137 f v real
  · exact orbit140 f v real
  · exact orbit141 f v real
  · exact orbit144 f v real
  · exact orbit145 f v real
  · exact orbit148 f v real
  · exact orbit149 f v real
  · exact orbit152 f v real
  · exact orbit166 f v real

end Erdos132.ThirteenExtremalSpectra04
#print axioms Erdos132.ThirteenExtremalSpectra04.calibrated
