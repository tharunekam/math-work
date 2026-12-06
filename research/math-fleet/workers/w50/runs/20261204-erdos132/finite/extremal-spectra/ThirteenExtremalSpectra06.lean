import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra06

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit222 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11229891389485629246375784696959451898748798036801515624396320670331968 f v) :
    Agrees v [13,4,3,7,1,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,3,9,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨0,11,3,9,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,11,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨0,11,3,9,4⟩ : Rhombus) (by decide)
  change v 2+v 6-v 3-v 4 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨0,11,3,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 6-v 4 = v 8+v 5-v 1-v 1 at h4
  have h5 := row real (⟨1,5,2,9,1⟩ : Rhombus) (by decide)
  change v 8+v 6-v 2-v 2 = v 0+v 3-v 0-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4 + (-5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (-7:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h3 + (-5:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-1:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (-10:ℝ)*h4 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-12:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (16:ℝ)*h0 + (-9:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-12:ℝ)*h4 + (-2:ℝ)*h5

private theorem orbit224 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8223896821780054520519934307985470827256180308506248804889663231341632 f v) :
    Agrees v [13,4,3,7,1,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,3,9,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨0,11,3,9,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,11,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨0,11,3,9,4⟩ : Rhombus) (by decide)
  change v 2+v 6-v 3-v 4 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨0,11,3,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 6-v 4 = v 8+v 5-v 1-v 1 at h4
  have h5 := row real (⟨0,12,4,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 1-v 3 = v 8+v 6-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h1 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-8:ℝ)*h1 + (5:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4 + (5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (14:ℝ)*h0 + (-10:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h3 + (-5:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-7:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (-10:ℝ)*h4 + (6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (-6:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (18:ℝ)*h0 + (-11:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-12:ℝ)*h4 + (2:ℝ)*h5

private theorem orbit225 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11445572608729113936846665353670252221632637443153203433547320579961920 f v) :
    Agrees v [13,4,3,7,1,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,3,11,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 0-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,9,3,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,9,3,11,5⟩ : Rhombus) (by decide)
  change v 3+v 2-v 4-v 0 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,9,3,11,6⟩ : Rhombus) (by decide)
  change v 3+v 4-v 5-v 2 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨1,5,2,9,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 2-v 2 = v 0+v 3-v 0-v 1 at h4
  have h5 := row real (⟨1,5,2,9,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 3-v 4 = v 0+v 3-v 0-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (4:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (7:ℝ)*h2 + (2:ℝ)*h3 + (2:ℝ)*h4 + (-5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (1:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h4 + (-10:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (9:ℝ)*h2 + (-3:ℝ)*h3 + (10:ℝ)*h4 + (-12:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-13:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3 + (9:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit226 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11890451214418821104708192895834783876365653429105570368983215368680512 f v) :
    Agrees v [13,4,3,7,1,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,3,11,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 0-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,9,3,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,9,3,11,5⟩ : Rhombus) (by decide)
  change v 3+v 2-v 4-v 0 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,9,3,11,6⟩ : Rhombus) (by decide)
  change v 3+v 4-v 5-v 2 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,9,3,11,12⟩ : Rhombus) (by decide)
  change v 5+v 4-v 3-v 3 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨0,12,4,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 1-v 3 = v 8+v 5-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (2:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4 + (5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-14:ℝ)*h0 + (10:ℝ)*h2 + (2:ℝ)*h3 + (5:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (7:ℝ)*h2 + (4:ℝ)*h3 + (10:ℝ)*h4 + (6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (12:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-13:ℝ)*h1 + (6:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4 + (-6:ℝ)*h5

private theorem orbit236 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15216947459661713140919424281096060287651244659415431376109898016633920 f v) :
    Agrees v [13,4,9,1,7,3,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,3,7,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 4 = v 8+v 6-v 1-v 1 at h0
  have h1 := row real (⟨0,11,3,7,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 6-v 1-v 1 at h1
  have h2 := row real (⟨0,11,3,7,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 4-v 3 = v 8+v 6-v 1-v 1 at h2
  have h3 := row real (⟨0,11,3,7,5⟩ : Rhombus) (by decide)
  change v 3+v 4-v 5-v 3 = v 8+v 6-v 1-v 1 at h3
  have h4 := row real (⟨0,11,3,7,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 3 = v 8+v 6-v 1-v 1 at h4
  have h5 := row real (⟨1,5,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 5-v 5 = v 0+v 3-v 1-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (11:ℝ)*h1 + (-2:ℝ)*h2 + (-6:ℝ)*h3 + (-1:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (2:ℝ)*h1 + (15:ℝ)*h2 + (6:ℝ)*h3 + (-12:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (5:ℝ)*h3 + (-10:ℝ)*h4 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (9:ℝ)*h3 + (-5:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (5:ℝ)*h1 + (5:ℝ)*h2 + (2:ℝ)*h3 + (-4:ℝ)*h4 + (-5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (20:ℝ)*h1 + (-6:ℝ)*h2 + (-18:ℝ)*h3 + (-3:ℝ)*h4 + (6:ℝ)*h5

private theorem orbit237 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8665247855474496407581995521540540494205042169197191172795745274573888 f v) :
    Agrees v [13,4,9,1,7,3,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,12,3,7,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 4 = v 8+v 6-v 1-v 1 at h0
  have h1 := row real (⟨0,12,3,7,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 6-v 1-v 1 at h1
  have h2 := row real (⟨0,12,3,7,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 4-v 3 = v 8+v 6-v 1-v 1 at h2
  have h3 := row real (⟨0,12,3,7,5⟩ : Rhombus) (by decide)
  change v 3+v 4-v 5-v 3 = v 8+v 6-v 1-v 1 at h3
  have h4 := row real (⟨0,12,3,7,9⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 3 = v 8+v 6-v 1-v 1 at h4
  have h5 := row real (⟨1,5,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 5-v 5 = v 0+v 3-v 1-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (11:ℝ)*h1 + (-2:ℝ)*h2 + (-6:ℝ)*h3 + (-1:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (2:ℝ)*h1 + (15:ℝ)*h2 + (6:ℝ)*h3 + (-12:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (5:ℝ)*h3 + (-10:ℝ)*h4 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (9:ℝ)*h3 + (-5:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (5:ℝ)*h1 + (5:ℝ)*h2 + (2:ℝ)*h3 + (-4:ℝ)*h4 + (-5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (20:ℝ)*h1 + (-6:ℝ)*h2 + (-18:ℝ)*h3 + (-3:ℝ)*h4 + (6:ℝ)*h5

private theorem orbit259 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10798308157654144383039237276272330431150038612679612858778405506424840 f v) :
    Agrees v [7,3,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,12,5,9,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 3 = v 8+v 6-v 2-v 2 at h0
  have h1 := row real (⟨0,12,5,9,2⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 0 = v 8+v 6-v 2-v 2 at h1
  have h2 := row real (⟨0,12,5,9,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 3 = v 8+v 6-v 2-v 2 at h2
  have h3 := row real (⟨0,12,5,9,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 6-v 2-v 2 at h3
  have h4 := row real (⟨0,12,5,9,11⟩ : Rhombus) (by decide)
  change v 5+v 3-v 0-v 1 = v 8+v 6-v 2-v 2 at h4
  have h5 := row real (⟨1,7,3,5,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (2:ℝ)*h3 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (5:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (3:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (-3:ℝ)*h3 + (7:ℝ)*h4 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (8:ℝ)*h3 + (6:ℝ)*h5

private theorem orbit300 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14857800888493475882176146394120213927658973318971164902701418696245384 f v) :
    Agrees v [7,12,4,3,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 6-v 4 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,9,4⟩ : Rhombus) (by decide)
  change v 0+v 4-v 4-v 3 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,2,3,9,6⟩ : Rhombus) (by decide)
  change v 3+v 6-v 0-v 4 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨1,3,5,8,4⟩ : Rhombus) (by decide)
  change v 0+v 4-v 4-v 2 = v 0+v 2-v 0-v 4 at h4
  have h5 := row real (⟨1,3,5,8,10⟩ : Rhombus) (by decide)
  change v 4+v 5-v 0-v 2 = v 0+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (-6:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-2:ℝ)*h2 + (-2:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-6:ℝ)*h1 + (2:ℝ)*h2 + (2:ℝ)*h3 + (-10:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (-1:ℝ)*h4

private theorem orbit302 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18748326937296717566441608460818602581879703131907059990281947599745160 f v) :
    Agrees v [7,13,4,1,9,3,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,3,10,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 5 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,3,10,2⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 1 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,9,3,10,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,3,10,4⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 1 = v 8+v 2-v 2-v 2 at h3
  have h4 := row real (⟨0,9,3,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 5-v 5 = v 8+v 2-v 2-v 2 at h4
  have h5 := row real (⟨1,3,5,8,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 3 = v 0+v 2-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-7:ℝ)*h3 + (-2:ℝ)*h4 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h4 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (2:ℝ)*h4 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h4 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (-1:ℝ)*h4 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (-7:ℝ)*h2 + (3:ℝ)*h4 + (-6:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (11229891389485629246375784696959451898748798036801515624396320670331968, [13,4,3,7,1,12,9]),
  (8223896821780054520519934307985470827256180308506248804889663231341632, [13,4,3,7,1,12,9]),
  (11445572608729113936846665353670252221632637443153203433547320579961920, [13,4,3,7,1,9,12]),
  (11890451214418821104708192895834783876365653429105570368983215368680512, [13,4,3,7,1,9,12]),
  (15216947459661713140919424281096060287651244659415431376109898016633920, [13,4,9,1,7,3,12]),
  (8665247855474496407581995521540540494205042169197191172795745274573888, [13,4,9,1,7,3,12]),
  (10798308157654144383039237276272330431150038612679612858778405506424840, [7,3,4,1,9,13,12]),
  (14857800888493475882176146394120213927658973318971164902701418696245384, [7,12,4,3,1,13,9]),
  (18748326937296717566441608460818602581879703131907059990281947599745160, [7,13,4,1,9,3,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit222 f v real
  · exact orbit224 f v real
  · exact orbit225 f v real
  · exact orbit226 f v real
  · exact orbit236 f v real
  · exact orbit237 f v real
  · exact orbit259 f v real
  · exact orbit300 f v real
  · exact orbit302 f v real

end Erdos132.ThirteenExtremalSpectra06
#print axioms Erdos132.ThirteenExtremalSpectra06.calibrated
