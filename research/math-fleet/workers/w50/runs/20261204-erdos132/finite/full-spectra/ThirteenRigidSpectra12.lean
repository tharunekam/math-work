import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra12

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit178 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7261726263747522701394926688592096021696682839936803920464813350818880 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,5,6,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,4,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h3
  have h4 := row real (⟨2,4,9,11,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h4
  have h5 := row real (⟨3,7,5,10,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 4-v 1-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (7:ℝ)*h1 + (-13:ℝ)*h2 + (-13:ℝ)*h3 + (7:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (9:ℝ)*h4 + (-9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (-13:ℝ)*h2 + (4:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (12:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit179 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1633837406621651068867216249075466067558229582039207633446925465916480 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨1,4,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h1
  have h2 := row real (⟨2,4,9,11,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h2
  have h3 := row real (⟨3,5,6,8,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 3-v 3 = v 1+v 1-v 3-v 5 at h3
  have h4 := row real (⟨3,7,5,10,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 4-v 1-v 6 at h4
  have h5 := row real (⟨3,5,6,8,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 1+v 1-v 3-v 5 at h5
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
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h2 + (10:ℝ)*h3 + (-4:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (12:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit180 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15637859140023448161142855128872189928874190370282444041324600436008000 f v) :
    Agrees v [4,3,1,13,7,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,10,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 6 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,3,8,9,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,4,7,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,2,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,3,8,9,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 0 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,5,6,11,3⟩ : Rhombus) (by decide)
  change v 3+v 0-v 4-v 5 = v 0+v 2-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (-4:ℝ)*h3 + (9:ℝ)*h4 + (4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0

private theorem orbit181 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5325730579404686352786939682480020061599988418024304183843638137660480 f v) :
    Agrees v [4,3,1,13,7,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,10,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,3,8,9,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,6,5,7,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,2,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,3,8,9,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 0 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,5,6,11,3⟩ : Rhombus) (by decide)
  change v 3+v 0-v 4-v 6 = v 0+v 2-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (-4:ℝ)*h3 + (9:ℝ)*h4 + (4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h4

private theorem orbit182 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14414517027706459337141954926695523449864870076133415233818436221609024 f v) :
    Agrees v [4,3,1,13,7,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,10,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,3,8,9,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,5,6,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,2,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,3,8,9,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 0 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨2,4,7,11,3⟩ : Rhombus) (by decide)
  change v 3+v 0-v 4-v 6 = v 0+v 2-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (-4:ℝ)*h3 + (9:ℝ)*h4 + (4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h4

private theorem orbit183 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5383013884857596679820815813400141249701364054474699411732903389373504 f v) :
    Agrees v [4,3,1,13,7,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,10,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,3,8,9,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,6,5,7,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,2,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,3,8,9,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 0 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,7,6,12,3⟩ : Rhombus) (by decide)
  change v 3+v 4-v 4-v 5 = v 0+v 2-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h2 + (-3:ℝ)*h4 + (4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h4

private theorem orbit184 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 38455936964305778523951559993856298333165241358831715631275179091008 f v) :
    Agrees v [12,9,3,1,7,4,16] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,9,12,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,3,4,5,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,1,9,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 5-v 6 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨0,9,11,12,4⟩ : Rhombus) (by decide)
  change v 2+v 3-v 4-v 3 = v 8+v 5-v 5-v 5 at h3
  have h4 := row real (⟨1,5,3,4,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 2-v 1-v 2 at h4
  have h5 := row real (⟨4,5,6,9,4⟩ : Rhombus) (by decide)
  change v 8+v 2-v 3-v 3 = v 2+v 2-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h4 + (-12:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-12:ℝ)*h3 + (3:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 6=((16:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-12:ℝ)*h2

private theorem orbit185 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3951586524068215260361452420828352619147839764371486048082451873506368 f v) :
    Agrees v [12,9,3,1,7,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,5,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,4,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,4,6,12,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨1,5,3,4,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 2-v 1-v 2 at h3
  have h4 := row real (⟨4,9,6,7,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 5-v 3-v 4 at h4
  have h5 := row real (⟨1,3,7,10,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 4 = v 0+v 1-v 4-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (1:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (4:ℝ)*h1 + (-12:ℝ)*h2 + (7:ℝ)*h3 + (12:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1 + (-12:ℝ)*h2 + (4:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (-12:ℝ)*h2 + (13:ℝ)*h3 + (12:ℝ)*h4 + (12:ℝ)*h5

private theorem orbit186 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5358342906821904027221986930852268851662685673087620692986503727428672 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,3,9,12,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 1-v 4-v 1 at h1
  have h2 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h2
  have h3 := row real (⟨1,3,9,12,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 0-v 4 = v 0+v 1-v 4-v 1 at h3
  have h4 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h4
  have h5 := row real (⟨1,3,9,12,2⟩ : Rhombus) (by decide)
  change v 5+v 3-v 3-v 2 = v 0+v 1-v 4-v 1 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (5:ℝ)*h1 + (8:ℝ)*h2 + (4:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-3:ℝ)*h2 + (7:ℝ)*h3 + (2:ℝ)*h4

private theorem orbit187 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8360955971500244838932257700522273800971714209787940278711546472838208 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h1
  have h2 := row real (⟨2,3,8,11,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 1-v 3-v 4 at h2
  have h3 := row real (⟨3,5,7,12,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 3-v 0-v 1 at h3
  have h4 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h4
  have h5 := row real (⟨1,9,5,6,10⟩ : Rhombus) (by decide)
  change v 6+v 0-v 0-v 5 = v 0+v 4-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (-7:ℝ)*h3 + (4:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-1:ℝ)*h2 + (-7:ℝ)*h3 + (2:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (7261726263747522701394926688592096021696682839936803920464813350818880, [13,3,7,1,9,4,12]),
  (1633837406621651068867216249075466067558229582039207633446925465916480, [13,3,7,1,9,4,12]),
  (15637859140023448161142855128872189928874190370282444041324600436008000, [4,3,1,13,7,9,12]),
  (5325730579404686352786939682480020061599988418024304183843638137660480, [4,3,1,13,7,12,9]),
  (14414517027706459337141954926695523449864870076133415233818436221609024, [4,3,1,13,7,12,9]),
  (5383013884857596679820815813400141249701364054474699411732903389373504, [4,3,1,13,7,12,9]),
  (38455936964305778523951559993856298333165241358831715631275179091008, [12,9,3,1,7,4,16]),
  (3951586524068215260361452420828352619147839764371486048082451873506368, [12,9,3,1,7,4,13]),
  (5358342906821904027221986930852268851662685673087620692986503727428672, [7,1,9,3,4,12,13]),
  (8360955971500244838932257700522273800971714209787940278711546472838208, [7,1,9,3,4,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit178 f v real
  · exact orbit179 f v real
  · exact orbit180 f v real
  · exact orbit181 f v real
  · exact orbit182 f v real
  · exact orbit183 f v real
  · exact orbit184 f v real
  · exact orbit185 f v real
  · exact orbit186 f v real
  · exact orbit187 f v real

end Erdos132.ThirteenRigidSpectra12
#print axioms Erdos132.ThirteenRigidSpectra12.calibrated
