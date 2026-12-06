import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra05

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit168 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8556540890264370844374724048265083572897497073485732626812004457354304 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,12,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 2-v 6 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,5,6,12,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,5,6,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,5,6,12,4⟩ : Rhombus) (by decide)
  change v 2+v 3-v 5-v 1 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨0,5,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h4
  have h5 := row real (⟨0,5,6,12,7⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 2 = v 8+v 1-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (6:ℝ)*h2 + (-6:ℝ)*h3 + (8:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (10:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h1 + (-8:ℝ)*h2 + (-5:ℝ)*h3 + (11:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-5:ℝ)*h2 + (-8:ℝ)*h3 + (15:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (1:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (6:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit169 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10693116673277883472711113953810107252766541409279821214351956324226112 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,5,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,7,3,5,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,7,3,5,9⟩ : Rhombus) (by decide)
  change v 2+v 3-v 5-v 3 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,8,10,11,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 1-v 1 = v 8+v 5-v 5-v 5 at h4
  have h5 := row real (⟨0,8,10,11,10⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 6 = v 8+v 5-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (11:ℝ)*h1 + (-5:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (8:ℝ)*h1 + (-6:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (20:ℝ)*h1 + (-15:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (2:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (18:ℝ)*h1 + (6:ℝ)*h2 + (-12:ℝ)*h3 + (9:ℝ)*h4 + (-13:ℝ)*h5

private theorem orbit171 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11519818153184017682328265037204550509155715153732840937594357262947392 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,12,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 2-v 6 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,5,6,12,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,5,6,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,5,6,12,4⟩ : Rhombus) (by decide)
  change v 2+v 3-v 5-v 1 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨0,5,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h4
  have h5 := row real (⟨0,5,6,12,7⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 2 = v 8+v 1-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (6:ℝ)*h2 + (-6:ℝ)*h3 + (8:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (10:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h1 + (-8:ℝ)*h2 + (-5:ℝ)*h3 + (11:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-5:ℝ)*h2 + (-8:ℝ)*h3 + (15:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (1:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (6:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit172 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 284260389290812972509815459587837374900735855946805574506918446208064 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,5,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,7,3,5,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,7,3,5,9⟩ : Rhombus) (by decide)
  change v 2+v 3-v 5-v 3 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,7,3,5,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 4-v 1 = v 8+v 4-v 1-v 1 at h4
  have h5 := row real (⟨0,10,8,11,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 1-v 0 = v 8+v 6-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (10:ℝ)*h1 + (-3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (-7:ℝ)*h2 + (4:ℝ)*h3 + (2:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (12:ℝ)*h1 + (-14:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (17:ℝ)*h1 + (-9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (-7:ℝ)*h3 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (14:ℝ)*h1 + (-12:ℝ)*h2 + (-8:ℝ)*h3 + (9:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit175 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7208648869148292130446364629906501748679656154574959452675607748514880 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,12,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 2-v 6 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,5,6,12,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,5,6,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,5,6,12,4⟩ : Rhombus) (by decide)
  change v 2+v 3-v 5-v 1 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨0,5,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h4
  have h5 := row real (⟨0,5,6,12,7⟩ : Rhombus) (by decide)
  change v 4+v 1-v 5-v 2 = v 8+v 1-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (6:ℝ)*h2 + (-6:ℝ)*h3 + (8:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (10:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h1 + (-8:ℝ)*h2 + (-5:ℝ)*h3 + (11:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-5:ℝ)*h2 + (-8:ℝ)*h3 + (15:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (1:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (6:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit176 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11933379532208266179070787983805409973217866354932942998401506199311424 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,5,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,7,3,5,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,7,3,5,9⟩ : Rhombus) (by decide)
  change v 2+v 3-v 5-v 3 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,7,3,5,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 1-v 4 = v 8+v 4-v 1-v 1 at h4
  have h5 := row real (⟨0,10,8,11,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 6-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (10:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (-7:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (12:ℝ)*h1 + (-14:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (17:ℝ)*h1 + (-9:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (14:ℝ)*h1 + (-12:ℝ)*h2 + (-12:ℝ)*h3 + (9:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit204 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13825639991276332063287665028651074475653887529772164835420707165647936 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,10,1⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,10,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 1-v 5 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,5,7,10,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 0-v 4 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,5,7,10,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 6 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h4 + (2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit215 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12693214338451121158285419310139233015097152658945439676647464610935872 f v) :
    Agrees v [13,4,3,7,12,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,10,3,9,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,10,3,9,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 2 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,10,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,10,3,9,4⟩ : Rhombus) (by decide)
  change v 2+v 6-v 3-v 5 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,10,3,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 6-v 5 = v 8+v 4-v 1-v 1 at h4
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
  · change ((13:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-12:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-1:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (-10:ℝ)*h4 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (16:ℝ)*h0 + (-9:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-12:ℝ)*h4 + (-2:ℝ)*h5

private theorem orbit216 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11773201468191189524393906327520678650375022368637680456052008465052736 f v) :
    Agrees v [13,4,3,7,12,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,10,3,9,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,10,3,9,2⟩ : Rhombus) (by decide)
  change v 0+v 6-v 3-v 2 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,10,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,10,3,9,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 3-v 6 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨0,10,3,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 5-v 6 = v 8+v 4-v 1-v 1 at h4
  have h5 := row real (⟨0,11,4,7,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 1-v 3 = v 8+v 5-v 2-v 2 at h5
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
  · change ((13:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (-6:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (-6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (18:ℝ)*h0 + (-11:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-12:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-7:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (-10:ℝ)*h4 + (6:ℝ)*h5

private theorem orbit219 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11826276777429701988694073587543035210766690419164116273352992740717632 f v) :
    Agrees v [13,4,3,7,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,3,10,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 0-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,9,3,10,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,9,3,10,5⟩ : Rhombus) (by decide)
  change v 3+v 2-v 5-v 0 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,9,3,10,6⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 2 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,9,3,10,11⟩ : Rhombus) (by decide)
  change v 4+v 5-v 3-v 3 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨0,11,4,7,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 1-v 3 = v 8+v 4-v 2-v 2 at h5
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
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (12:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (7:ℝ)*h2 + (4:ℝ)*h3 + (10:ℝ)*h4 + (6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-13:ℝ)*h1 + (6:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4 + (-6:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (8556540890264370844374724048265083572897497073485732626812004457354304, [13,3,7,1,9,4,12]),
  (10693116673277883472711113953810107252766541409279821214351956324226112, [13,3,7,1,9,4,12]),
  (11519818153184017682328265037204550509155715153732840937594357262947392, [13,3,7,1,9,4,12]),
  (284260389290812972509815459587837374900735855946805574506918446208064, [13,3,7,1,9,4,12]),
  (7208648869148292130446364629906501748679656154574959452675607748514880, [13,3,7,1,9,4,12]),
  (11933379532208266179070787983805409973217866354932942998401506199311424, [13,3,7,1,9,4,12]),
  (13825639991276332063287665028651074475653887529772164835420707165647936, [3,1,7,4,9,13,12]),
  (12693214338451121158285419310139233015097152658945439676647464610935872, [13,4,3,7,12,1,9]),
  (11773201468191189524393906327520678650375022368637680456052008465052736, [13,4,3,7,12,9,1]),
  (11826276777429701988694073587543035210766690419164116273352992740717632, [13,4,3,7,9,1,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit168 f v real
  · exact orbit169 f v real
  · exact orbit171 f v real
  · exact orbit172 f v real
  · exact orbit175 f v real
  · exact orbit176 f v real
  · exact orbit204 f v real
  · exact orbit215 f v real
  · exact orbit216 f v real
  · exact orbit219 f v real

end Erdos132.ThirteenExtremalSpectra05
#print axioms Erdos132.ThirteenExtremalSpectra05.calibrated
