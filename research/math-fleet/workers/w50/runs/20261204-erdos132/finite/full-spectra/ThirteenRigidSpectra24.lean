import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra24

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit313 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9613570151759834211104401953967316266255601133744957440532709520008 f v) :
    Agrees v [12,9,4,3,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,5,6,11,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨0,4,5,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 0-v 3 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨6,7,8,9,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 4+v 5-v 3-v 2 at h4
  have h5 := row real (⟨4,7,9,10,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 5 = v 1+v 5-v 2-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h3 + (-12:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (9:ℝ)*h1 + (9:ℝ)*h3 + (-36:ℝ)*h4 + (12:ℝ)*h5

private theorem orbit314 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 37626626026191306044220152539733515249242998771879768252091708355208 f v) :
    Agrees v [12,9,4,3,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,4,5,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 0-v 3 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨3,6,7,12,3⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 4-v 5-v 4 at h3
  have h4 := row real (⟨3,11,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 2+v 5-v 4-v 5 at h4
  have h5 := row real (⟨3,6,7,12,1⟩ : Rhombus) (by decide)
  change v 2+v 5-v 4-v 6 = v 2+v 4-v 5-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (12:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (12:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (9:ℝ)*h1 + (9:ℝ)*h2 + (24:ℝ)*h3 + (-12:ℝ)*h4 + (-12:ℝ)*h5

private theorem orbit315 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22507350080007081239299366178780805816890670892223045233150053975958664 f v) :
    Agrees v [4,13,7,3,1,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,8,11,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨0,10,1,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨0,7,8,11,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 4-v 0 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨2,12,4,10,4⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 2+v 4-v 3-v 0 at h4
  have h5 := row real (⟨3,9,5,7,1⟩ : Rhombus) (by decide)
  change v 1+v 0-v 6-v 2 = v 2+v 0-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (1:ℝ)*h2 + (-4:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (-4:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2
  · change ((4:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1
  · change ((4:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (1:ℝ)*h2 + (-4:ℝ)*h3 + (4:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit316 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5261854031144033935265285642649352632404382717685032262695796890547336 f v) :
    Agrees v [12,1,7,9,3,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨4,6,9,12,4⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 2+v 4-v 5-v 2 at h0
  have h1 := row real (⟨4,7,6,9,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 2+v 1-v 4-v 5 at h1
  have h2 := row real (⟨4,11,10,12,4⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 2+v 0-v 6-v 2 at h2
  have h3 := row real (⟨2,10,6,8,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 1-v 4 = v 1+v 6-v 4-v 2 at h3
  have h4 := row real (⟨4,6,9,12,9⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 4 = v 2+v 4-v 5-v 2 at h4
  have h5 := row real (⟨3,12,5,7,2⟩ : Rhombus) (by decide)
  change v 4+v 3-v 2-v 1 = v 2+v 2-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (7:ℝ)*h2 + (7:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (9:ℝ)*h2 + (9:ℝ)*h3 + (6:ℝ)*h4 + (6:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h1 + (4:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (13:ℝ)*h2 + (1:ℝ)*h3 + (4:ℝ)*h4

private theorem orbit317 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14804922758372073736602234110626165474647361800907429881613858921322120 f v) :
    Agrees v [12,7,1,9,3,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,3,6,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨2,10,11,12,2⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 0-v 6-v 1 at h1
  have h2 := row real (⟨3,9,6,8,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 5-v 2-v 4 at h2
  have h3 := row real (⟨6,7,8,9,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 1-v 4-v 5 at h3
  have h4 := row real (⟨0,8,3,6,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 1-v 1 = v 8+v 4-v 2-v 2 at h4
  have h5 := row real (⟨4,6,5,12,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 3 = v 3+v 2-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (2:ℝ)*h2 + (2:ℝ)*h3 + (-7:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (2:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h4 + (-6:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-4:ℝ)*h2 + (8:ℝ)*h3 + (-4:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (12:ℝ)*h1 + (2:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4

private theorem orbit318 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8710599172951656963392174800904858390029682601448512981444588512904 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨5,7,9,11,5⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 2+v 4-v 3-v 4 at h2
  have h3 := row real (⟨5,7,9,11,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 4-v 5 = v 2+v 4-v 3-v 4 at h3
  have h4 := row real (⟨2,3,4,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 1 = v 1+v 2-v 3-v 5 at h4
  have h5 := row real (⟨6,8,9,10,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 5-v 5 = v 1+v 5-v 3-v 6 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (-18:ℝ)*h3 + (-6:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-9:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (-12:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (-9:ℝ)*h1 + (9:ℝ)*h2 + (-36:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit319 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1464863038859235505325040320552450455838040480505941896161569568499336 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨4,7,8,10,4⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 3+v 4-v 5-v 4 at h2
  have h3 := row real (⟨5,7,9,11,5⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 2+v 4-v 3-v 4 at h3
  have h4 := row real (⟨4,7,8,10,1⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 6 = v 3+v 4-v 5-v 4 at h4
  have h5 := row real (⟨2,3,4,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 1 = v 1+v 2-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-3:ℝ)*h1 + (18:ℝ)*h2 + (-9:ℝ)*h3 + (-6:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-3:ℝ)*h1 + (12:ℝ)*h2 + (-9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (-9:ℝ)*h1 + (24:ℝ)*h2 + (-15:ℝ)*h3 + (-12:ℝ)*h4

private theorem orbit320 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11658243996858387992025320174986713424377230942097663838959482092693128 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨4,7,8,11,4⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 3+v 4-v 5-v 4 at h1
  have h2 := row real (⟨4,7,8,11,1⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 6 = v 3+v 4-v 5-v 4 at h2
  have h3 := row real (⟨4,7,8,11,2⟩ : Rhombus) (by decide)
  change v 4+v 5-v 3-v 5 = v 3+v 4-v 5-v 4 at h3
  have h4 := row real (⟨2,3,4,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 1 = v 1+v 2-v 3-v 5 at h4
  have h5 := row real (⟨2,3,4,12,5⟩ : Rhombus) (by decide)
  change v 0+v 1-v 5-v 6 = v 1+v 2-v 3-v 5 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (9:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (-6:ℝ)*h4 + (-3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (9:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-9:ℝ)*h5

private theorem orbit321 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1471496270605611969201098595874758497492579916104583529104937791301256 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨4,10,7,8,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 3+v 5-v 4-v 5 at h2
  have h3 := row real (⟨5,9,7,10,5⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 2+v 3-v 4-v 5 at h3
  have h4 := row real (⟨5,6,9,10,4⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 1 = v 2+v 1-v 3-v 5 at h4
  have h5 := row real (⟨6,8,9,11,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 5-v 5 = v 1+v 5-v 3-v 6 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (18:ℝ)*h3 + (-6:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (12:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (-9:ℝ)*h1 + (27:ℝ)*h2 + (36:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit322 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11664878668069748207182264947188063220700260500523339680566342677735048 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨4,7,8,11,4⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 3+v 4-v 5-v 4 at h2
  have h3 := row real (⟨4,10,7,8,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 3+v 5-v 4-v 5 at h3
  have h4 := row real (⟨4,7,8,11,1⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 6 = v 3+v 4-v 5-v 4 at h4
  have h5 := row real (⟨5,6,9,10,4⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 1 = v 2+v 1-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-3:ℝ)*h1 + (18:ℝ)*h2 + (9:ℝ)*h3 + (-6:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-3:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (-9:ℝ)*h1 + (24:ℝ)*h2 + (15:ℝ)*h3 + (-12:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (9613570151759834211104401953967316266255601133744957440532709520008, [12,9,4,3,1,7,13]),
  (37626626026191306044220152539733515249242998771879768252091708355208, [12,9,4,3,1,7,13]),
  (22507350080007081239299366178780805816890670892223045233150053975958664, [4,13,7,3,1,12,9]),
  (5261854031144033935265285642649352632404382717685032262695796890547336, [12,1,7,9,3,4,13]),
  (14804922758372073736602234110626165474647361800907429881613858921322120, [12,7,1,9,3,4,13]),
  (8710599172951656963392174800904858390029682601448512981444588512904, [12,9,3,4,1,7,13]),
  (1464863038859235505325040320552450455838040480505941896161569568499336, [12,9,3,4,1,7,13]),
  (11658243996858387992025320174986713424377230942097663838959482092693128, [12,9,3,4,1,7,13]),
  (1471496270605611969201098595874758497492579916104583529104937791301256, [12,9,3,4,1,7,13]),
  (11664878668069748207182264947188063220700260500523339680566342677735048, [12,9,3,4,1,7,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit313 f v real
  · exact orbit314 f v real
  · exact orbit315 f v real
  · exact orbit316 f v real
  · exact orbit317 f v real
  · exact orbit318 f v real
  · exact orbit319 f v real
  · exact orbit320 f v real
  · exact orbit321 f v real
  · exact orbit322 f v real

end Erdos132.ThirteenRigidSpectra24
#print axioms Erdos132.ThirteenRigidSpectra24.calibrated
