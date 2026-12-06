import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra00

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit000 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19014463471622380551310921033539075383604677133640369356311742163980800 f v) :
    Agrees v [3,1,9,12,4,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 4-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 0-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4

private theorem orbit003 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1302186543442204670673334487788808690784078626149428314327497251492352 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,2,9,12,10⟩ : Rhombus) (by decide)
  change v 2+v 6-v 5-v 3 = v 8+v 0-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-14:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit006 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 708542183495819728084876010643239251217345507989982787942057424982528 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,3,2,6,10⟩ : Rhombus) (by decide)
  change v 2+v 5-v 1-v 6 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit012 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3565987790814343410703792719860748267205533419401550317495829863076352 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,2,3,7,10⟩ : Rhombus) (by decide)
  change v 2+v 5-v 6-v 1 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit018 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3565567158912743900446099785567715716176124635987276683658179811217920 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,1,4,8,10⟩ : Rhombus) (by decide)
  change v 2+v 6-v 5-v 3 = v 8+v 0-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-14:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit024 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12628208604362607265287002581603472633398068239271884632567101700182528 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,1,4,8,10⟩ : Rhombus) (by decide)
  change v 2+v 6-v 3-v 5 = v 8+v 0-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-14:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit029 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2272224026955354246758294225345931873576332246757039599657738259403264 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,1,4,8,10⟩ : Rhombus) (by decide)
  change v 2+v 6-v 3-v 5 = v 8+v 0-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-14:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit034 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12628523718435123592343145267283900865340734628534628827920738392478208 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,2,9,12,10⟩ : Rhombus) (by decide)
  change v 2+v 6-v 3-v 5 = v 8+v 0-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-14:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit039 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2275904196240666655875980385370620513754268903333972865712575366566400 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,4,8,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,4,8,9⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,2,3,7,11⟩ : Rhombus) (by decide)
  change v 2+v 5-v 6-v 1 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit047 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8426713261365728145449788105583961019056923233844118836866619770732608 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨0,12,8,10,5⟩ : Rhombus) (by decide)
  change v 0+v 0-v 2-v 5 = v 8+v 3-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (19014463471622380551310921033539075383604677133640369356311742163980800, [3,1,9,12,4,7]),
  (1302186543442204670673334487788808690784078626149428314327497251492352, [3,1,4,9,12,7,13]),
  (708542183495819728084876010643239251217345507989982787942057424982528, [3,1,4,9,12,7,13]),
  (3565987790814343410703792719860748267205533419401550317495829863076352, [3,1,4,9,12,7,13]),
  (3565567158912743900446099785567715716176124635987276683658179811217920, [3,1,4,9,12,7,13]),
  (12628208604362607265287002581603472633398068239271884632567101700182528, [3,1,4,9,12,7,13]),
  (2272224026955354246758294225345931873576332246757039599657738259403264, [3,1,4,9,12,7,13]),
  (12628523718435123592343145267283900865340734628534628827920738392478208, [3,1,4,9,12,7,13]),
  (2275904196240666655875980385370620513754268903333972865712575366566400, [3,1,4,9,12,7,13]),
  (8426713261365728145449788105583961019056923233844118836866619770732608, [7,9,3,1,4,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit000 f v real
  · exact orbit003 f v real
  · exact orbit006 f v real
  · exact orbit012 f v real
  · exact orbit018 f v real
  · exact orbit024 f v real
  · exact orbit029 f v real
  · exact orbit034 f v real
  · exact orbit039 f v real
  · exact orbit047 f v real

end Erdos132.ThirteenExtremalSpectra00
#print axioms Erdos132.ThirteenExtremalSpectra00.calibrated
