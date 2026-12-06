import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra21

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit281 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23632302361815752753413976044104075548967111370339008637036124238361608 f v) :
    Agrees v [9,3,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 1-v 4-v 4 at h0
  have h1 := row real (⟨0,3,2,9,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,2,7,12,9⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 2 = v 8+v 1-v 4-v 4 at h2
  have h3 := row real (⟨0,3,2,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 6-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨5,7,8,9,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 3+v 4-v 2-v 1 at h4
  have h5 := row real (⟨1,4,6,11,3⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 0+v 2-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (-9:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (7:ℝ)*h1 + (-9:ℝ)*h2 + (-9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1
  · change ((9:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (13:ℝ)*h1 + (-9:ℝ)*h2 + (-27:ℝ)*h4 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-9:ℝ)*h3

private theorem orbit282 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14850103621263794447732725124652919683371457787725912059064982471848968 f v) :
    Agrees v [13,4,7,1,9,3,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,2,10,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,9,5,12,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨0,7,2,10,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 0-v 2 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨2,5,9,12,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 1+v 3-v 5-v 3 at h3
  have h4 := row real (⟨1,4,3,7,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 1 = v 0+v 2-v 0-v 1 at h4
  have h5 := row real (⟨4,11,5,6,1⟩ : Rhombus) (by decide)
  change v 4+v 5-v 2-v 3 = v 2+v 2-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (8:ℝ)*h2 + (-5:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (2:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (7/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-3/2:ℝ)*h3 + (-9:ℝ)*h4 + (13/2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (9:ℝ)*h1 + (24:ℝ)*h2 + (-15:ℝ)*h3 + (-12:ℝ)*h4

private theorem orbit283 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11839316579116331722560899189319095065729077050644564605005194734220296 f v) :
    Agrees v [3,4,9,12,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,7,12,7⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,5,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨3,7,8,12,3⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 0+v 5-v 1-v 5 at h2
  have h3 := row real (⟨5,9,6,10,5⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 3+v 4-v 4-v 6 at h3
  have h4 := row real (⟨3,7,8,12,4⟩ : Rhombus) (by decide)
  change v 0+v 1-v 5-v 4 = v 0+v 5-v 1-v 5 at h4
  have h5 := row real (⟨1,4,6,7,12⟩ : Rhombus) (by decide)
  change v 4+v 4-v 2-v 5 = v 0+v 2-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (9:ℝ)*h2 + (-9/2:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (6:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3

private theorem orbit284 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4826390067388323356725308318470568916181960065147344270125468973675528 f v) :
    Agrees v [3,4,9,12,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨5,6,9,11,5⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 3+v 4-v 4-v 6 at h1
  have h2 := row real (⟨2,9,7,11,5⟩ : Rhombus) (by decide)
  change v 1+v 5-v 4-v 5 = v 1+v 4-v 5-v 6 at h2
  have h3 := row real (⟨1,4,6,7,11⟩ : Rhombus) (by decide)
  change v 4+v 4-v 5-v 2 = v 0+v 2-v 4-v 5 at h3
  have h4 := row real (⟨4,5,9,10,3⟩ : Rhombus) (by decide)
  change v 0+v 2-v 1-v 4 = v 2+v 3-v 4-v 6 at h4
  have h5 := row real (⟨4,9,8,10,1⟩ : Rhombus) (by decide)
  change v 3+v 4-v 4-v 6 = v 2+v 4-v 1-v 6 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1/3:ℝ)*h0 + (5/3:ℝ)*h1 + (5/3:ℝ)*h2 + (2/3:ℝ)*h3 + (-10/3:ℝ)*h4 + (-4/3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3 + (-8:ℝ)*h4 + (-5:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (5:ℝ)*h2 + (2:ℝ)*h3 + (-10:ℝ)*h4 + (-4:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-2/3:ℝ)*h0 + (8/3:ℝ)*h1 + (8/3:ℝ)*h2 + (5/3:ℝ)*h3 + (-16/3:ℝ)*h4 + (-10/3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1/3:ℝ)*h0 + (-4/3:ℝ)*h1 + (5/3:ℝ)*h2 + (2/3:ℝ)*h3 + (-1/3:ℝ)*h4 + (-4/3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-5/3:ℝ)*h0 + (20/3:ℝ)*h1 + (20/3:ℝ)*h2 + (8/3:ℝ)*h3 + (-31/3:ℝ)*h4 + (-16/3:ℝ)*h5

private theorem orbit285 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11808740619111014600774179241926250613819457381385173669827973582566408 f v) :
    Agrees v [3,4,9,12,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨2,7,9,10,2⟩ : Rhombus) (by decide)
  change v 8+v 0-v 0-v 0 = v 1+v 5-v 4-v 5 at h1
  have h2 := row real (⟨2,12,7,9,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 1+v 4-v 5-v 4 at h2
  have h3 := row real (⟨5,6,9,11,5⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 3+v 4-v 4-v 6 at h3
  have h4 := row real (⟨2,7,9,10,4⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 6 = v 1+v 5-v 4-v 5 at h4
  have h5 := row real (⟨1,4,6,7,11⟩ : Rhombus) (by decide)
  change v 4+v 4-v 5-v 2 = v 0+v 2-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (15/2:ℝ)*h1 + (-3:ℝ)*h2 + (-3/2:ℝ)*h3 + (-3/2:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (5:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (8:ℝ)*h1 + (-5:ℝ)*h2 + (-1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit286 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4071196446384517305973194907885164458033016783582070132561440838923272 f v) :
    Agrees v [3,4,9,12,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨2,7,9,10,2⟩ : Rhombus) (by decide)
  change v 8+v 0-v 0-v 0 = v 1+v 5-v 4-v 5 at h1
  have h2 := row real (⟨5,6,9,11,5⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 3+v 4-v 4-v 6 at h2
  have h3 := row real (⟨2,7,9,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 1-v 4 = v 1+v 5-v 4-v 5 at h3
  have h4 := row real (⟨2,7,9,10,4⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 6 = v 1+v 5-v 4-v 5 at h4
  have h5 := row real (⟨1,4,6,7,11⟩ : Rhombus) (by decide)
  change v 4+v 4-v 5-v 2 = v 0+v 2-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (21/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-3:ℝ)*h3 + (-3/2:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (12:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (7:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (13:ℝ)*h1 + (-1:ℝ)*h2 + (-5:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit287 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 20882308987072524021188005335481188255848399599340445891902557013999688 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,9,2,3,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,2,8,12,9⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 2 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,9,2,3,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,9,2,3,10⟩ : Rhombus) (by decide)
  change v 4+v 1-v 1-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨5,10,7,11,6⟩ : Rhombus) (by decide)
  change v 1+v 0-v 2-v 0 = v 0+v 4-v 2-v 5 at h5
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
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-7:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-7:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (12:ℝ)*h2 + (12:ℝ)*h3 + (-7:ℝ)*h4

private theorem orbit288 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 779906683789307837499355280870306382725829573897473214680695336698952 f v) :
    Agrees v [7,13,1,3,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,4,12,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨1,2,3,9,3⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 1-v 1-v 5 at h1
  have h2 := row real (⟨1,3,8,11,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 1-v 0-v 6 at h2
  have h3 := row real (⟨1,9,6,8,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 5-v 3-v 0 at h3
  have h4 := row real (⟨1,2,3,9,10⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 5 = v 0+v 1-v 1-v 5 at h4
  have h5 := row real (⟨1,2,3,9,12⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 3 = v 0+v 1-v 1-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1 + (7:ℝ)*h2 + (-5:ℝ)*h3 + (7:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (7:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4

private theorem orbit289 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4662073199745891403598680549810889019556534193675871065525970428593224 f v) :
    Agrees v [7,13,1,3,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,3,9,3⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 1-v 1-v 5 at h0
  have h1 := row real (⟨1,3,8,11,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 1-v 0-v 6 at h1
  have h2 := row real (⟨1,9,6,8,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 5-v 3-v 0 at h2
  have h3 := row real (⟨1,2,3,9,10⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 5 = v 0+v 1-v 1-v 5 at h3
  have h4 := row real (⟨1,9,6,8,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 2-v 2 = v 0+v 5-v 3-v 0 at h4
  have h5 := row real (⟨1,12,4,7,2⟩ : Rhombus) (by decide)
  change v 4+v 3-v 0-v 2 = v 0+v 0-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h2 + (7:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3/2:ℝ)*h0 + (-1:ℝ)*h2 + (-1/2:ℝ)*h4 + (7/2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (7:ℝ)*h1 + (-6:ℝ)*h2 + (7:ℝ)*h3 + (4:ℝ)*h4

private theorem orbit290 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14949505304717462914540335129761485142187196763263658921989657197651016 f v) :
    Agrees v [4,13,7,3,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,1,10,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 6 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,7,1,10,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨1,8,5,6,5⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 0+v 2-v 2-v 3 at h2
  have h3 := row real (⟨2,5,3,7,1⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 0 = v 1+v 2-v 1-v 0 at h3
  have h4 := row real (⟨1,8,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 0+v 2-v 2-v 3 at h4
  have h5 := row real (⟨4,8,7,9,1⟩ : Rhombus) (by decide)
  change v 4+v 3-v 0-v 2 = v 2+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (2:ℝ)*h2 + (4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4 + (2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0

def profiles : List (ℕ × List ℕ) := [
  (23632302361815752753413976044104075548967111370339008637036124238361608, [9,3,4,7,1,13,12]),
  (14850103621263794447732725124652919683371457787725912059064982471848968, [13,4,7,1,9,3,12]),
  (11839316579116331722560899189319095065729077050644564605005194734220296, [3,4,9,12,7,1,13]),
  (4826390067388323356725308318470568916181960065147344270125468973675528, [3,4,9,12,7,1,13]),
  (11808740619111014600774179241926250613819457381385173669827973582566408, [3,4,9,12,7,1,13]),
  (4071196446384517305973194907885164458033016783582070132561440838923272, [3,4,9,12,7,1,13]),
  (20882308987072524021188005335481188255848399599340445891902557013999688, [7,3,4,1,9,13,12]),
  (779906683789307837499355280870306382725829573897473214680695336698952, [7,13,1,3,9,4,12]),
  (4662073199745891403598680549810889019556534193675871065525970428593224, [7,13,1,3,9,4,12]),
  (14949505304717462914540335129761485142187196763263658921989657197651016, [4,13,7,3,9,1,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit281 f v real
  · exact orbit282 f v real
  · exact orbit283 f v real
  · exact orbit284 f v real
  · exact orbit285 f v real
  · exact orbit286 f v real
  · exact orbit287 f v real
  · exact orbit288 f v real
  · exact orbit289 f v real
  · exact orbit290 f v real

end Erdos132.ThirteenRigidSpectra21
#print axioms Erdos132.ThirteenRigidSpectra21.calibrated
