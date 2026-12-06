import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra14

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit198 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13160245670036874290837760430539374605943302537372403381936559579214912 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,10,9,11,9⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,5,6,11,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h2
  have h3 := row real (⟨3,5,7,12,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 1+v 3-v 0-v 1 at h3
  have h4 := row real (⟨4,5,8,10,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 5 at h4
  have h5 := row real (⟨3,5,7,12,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 3-v 0-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (-7:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-3:ℝ)*h1 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (-12:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (7:ℝ)*h2 + (1:ℝ)*h3 + (-2:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit199 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 20998907739699473478154604010538790437664597514719036871835915351241792 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,3,9,12,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 1-v 4-v 1 at h1
  have h2 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h2
  have h3 := row real (⟨4,5,8,10,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 5 at h3
  have h4 := row real (⟨1,3,9,12,10⟩ : Rhombus) (by decide)
  change v 1+v 6-v 4-v 0 = v 0+v 1-v 4-v 1 at h4
  have h5 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (12:ℝ)*h1 + (8:ℝ)*h2 + (7:ℝ)*h3 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-3:ℝ)*h2 + (7:ℝ)*h4 + (2:ℝ)*h5

private theorem orbit200 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1809265615995020795168748633445623440536332809114480903253604069028928 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,10,9,12,9⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,5,6,12,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h2
  have h3 := row real (⟨1,11,6,10,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 6-v 0-v 5 at h3
  have h4 := row real (⟨4,5,8,10,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 5 at h4
  have h5 := row real (⟨1,5,6,12,4⟩ : Rhombus) (by decide)
  change v 4+v 3-v 1-v 0 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (-8:ℝ)*h2 + (2:ℝ)*h4 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-3:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h4 + (9:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h4 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (-12:ℝ)*h2 + (3:ℝ)*h4 + (12:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h1 + (-20:ℝ)*h2 + (-7:ℝ)*h3 + (5:ℝ)*h4 + (13:ℝ)*h5

private theorem orbit201 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2240664251564636413540750746728185832209811214348649093177047213159488 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h1
  have h2 := row real (⟨1,11,6,10,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 6-v 0-v 5 at h2
  have h3 := row real (⟨4,5,8,10,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 5 at h3
  have h4 := row real (⟨1,9,5,6,7⟩ : Rhombus) (by decide)
  change v 0+v 1-v 4-v 3 = v 0+v 4-v 3-v 0 at h4
  have h5 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-1:ℝ)*h4 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (15:ℝ)*h1 + (-9:ℝ)*h4 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-4:ℝ)*h4 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (20:ℝ)*h1 + (7:ℝ)*h3 + (-12:ℝ)*h4 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (24:ℝ)*h1 + (-7:ℝ)*h2 + (7:ℝ)*h3 + (-13:ℝ)*h4 + (2:ℝ)*h5

private theorem orbit202 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19055864912974063495142029738629290110757369099529656848381228054557760 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,10,3,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,10,3,11,4⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 5 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,8,4,10,6⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 5 = v 0+v 1-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit203 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17384348014023087790493952427058435132134538352914846951681094958527552 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,10,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 6 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,5,7,10,1⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,6,5,8,10⟩ : Rhombus) (by decide)
  change v 1+v 5-v 3-v 2 = v 1+v 2-v 3-v 1 at h4
  have h5 := row real (⟨2,9,7,8,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 0-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit205 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4328972443272242199264469199621289501664722070869524295720123402892352 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,10,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 6 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,11,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,5,7,10,1⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨0,11,3,12,4⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 5 = v 8+v 1-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h2 + (-9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h2 + (-9:ℝ)*h4

private theorem orbit206 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11439771497688944366762093393430165842864755539469483738615139915347008 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨2,12,6,11,4⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 5 = v 0+v 1-v 2-v 1 at h4
  have h5 := row real (⟨3,6,5,8,10⟩ : Rhombus) (by decide)
  change v 6+v 0-v 4-v 0 = v 1+v 2-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit207 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5461395103957006565638345653537916795196383745596853768129455934223424 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,11,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,11,3,12,4⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 5 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,8,4,11,6⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 5 = v 0+v 1-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit208 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5304767752266015537867958696984494494767711760324563069343742124962880 f v) :
    Agrees v [3,1,7,4,12,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 6 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,11,5,7,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨4,11,6,12,4⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 2+v 4-v 2-v 5 at h4
  have h5 := row real (⟨3,6,5,8,11⟩ : Rhombus) (by decide)
  change v 5+v 1-v 3-v 2 = v 1+v 2-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (-1:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-5:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-8:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4 + (4:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0

def profiles : List (ℕ × List ℕ) := [
  (13160245670036874290837760430539374605943302537372403381936559579214912, [7,1,9,3,4,12,13]),
  (20998907739699473478154604010538790437664597514719036871835915351241792, [7,1,9,3,4,12,13]),
  (1809265615995020795168748633445623440536332809114480903253604069028928, [7,1,9,3,4,12,13]),
  (2240664251564636413540750746728185832209811214348649093177047213159488, [7,1,9,3,4,12,13]),
  (19055864912974063495142029738629290110757369099529656848381228054557760, [3,1,7,4,9,13,12]),
  (17384348014023087790493952427058435132134538352914846951681094958527552, [3,1,7,4,9,13,12]),
  (4328972443272242199264469199621289501664722070869524295720123402892352, [3,1,7,4,9,13,12]),
  (11439771497688944366762093393430165842864755539469483738615139915347008, [3,1,7,4,9,13,12]),
  (5461395103957006565638345653537916795196383745596853768129455934223424, [3,1,7,4,9,13,12]),
  (5304767752266015537867958696984494494767711760324563069343742124962880, [3,1,7,4,12,13,9])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit198 f v real
  · exact orbit199 f v real
  · exact orbit200 f v real
  · exact orbit201 f v real
  · exact orbit202 f v real
  · exact orbit203 f v real
  · exact orbit205 f v real
  · exact orbit206 f v real
  · exact orbit207 f v real
  · exact orbit208 f v real

end Erdos132.ThirteenRigidSpectra14
#print axioms Erdos132.ThirteenRigidSpectra14.calibrated
