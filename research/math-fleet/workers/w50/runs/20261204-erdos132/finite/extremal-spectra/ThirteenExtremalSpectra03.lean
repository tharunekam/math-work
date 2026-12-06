import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra03

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit107 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7073098530417731527256626227414381613911184182823366544098514457928256 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,4,12,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,4,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,2,4,12,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,2,4,12,5⟩ : Rhombus) (by decide)
  change v 2+v 1-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,5,6,10,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 5 = v 8+v 2-v 2-v 2 at h4
  have h5 := row real (⟨0,5,6,10,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-8:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (9:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit109 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7180860765603602243876399247166577175895048346571373180324532817044032 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,12,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,3,12,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 3+v 2-v 1-v 5 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,6,10,12,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 6-v 0 = v 0+v 2-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h1 + (9:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit110 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8420990345544433562771044261405420928948741925475737591816575077130816 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,4,12,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,4,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,2,4,12,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,2,4,12,5⟩ : Rhombus) (by decide)
  change v 2+v 1-v 0-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,2,4,12,10⟩ : Rhombus) (by decide)
  change v 3+v 5-v 6-v 3 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 3+v 2-v 1-v 5 = v 8+v 0-v 0-v 0 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-8:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-6:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit111 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10521358428200487035675582240771721583549924701185993610410099817128512 f v) :
    Agrees v [3,1,4,7,12,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,12,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,3,12,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,3,12,11⟩ : Rhombus) (by decide)
  change v 4+v 5-v 6-v 3 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 3+v 2-v 1-v 6 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit112 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 6962647113641147644062173506257703899864983102987084308031738129228352 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,12,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,3,12,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 3+v 2-v 1-v 5 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨0,9,1,2,11⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 6 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit125 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 948304955982739895261692454451406647688532792370817964576553049072192 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 6 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,7,12,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,7,12,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,1,7,12,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h4
  have h5 := row real (⟨0,7,5,6,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (9:ℝ)*h2 + (12:ℝ)*h3 + (-17:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-6:ℝ)*h3 + (7:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h4

private theorem orbit129 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7903021534942753489392413876907481215816643331832815076740576635068992 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 6 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,7,12,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,7,12,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,1,7,12,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h4
  have h5 := row real (⟨0,7,5,6,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (9:ℝ)*h2 + (12:ℝ)*h3 + (-17:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-6:ℝ)*h3 + (7:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h4

private theorem orbit130 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5321593477526915397426123470980415344723448673713747051959035521475136 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,7,12,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 6 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,2,7,12,3⟩ : Rhombus) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,2,7,12,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,2,7,12,5⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨0,2,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h4
  have h5 := row real (⟨0,7,5,6,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (6:ℝ)*h2 + (12:ℝ)*h3 + (-17:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-6:ℝ)*h3 + (7:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h4

private theorem orbit131 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4343467722050090160126385548584137264879575924757128334037577682985536 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 6 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,7,12,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,7,12,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,1,7,12,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h4
  have h5 := row real (⟨0,7,5,6,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (9:ℝ)*h2 + (12:ℝ)*h3 + (-17:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-6:ℝ)*h3 + (7:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h4

private theorem orbit132 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8663786011424815855594851004934096846237490238808446864418560793190976 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,7,12,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 6 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,2,7,12,3⟩ : Rhombus) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,2,7,12,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,2,7,12,5⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨0,2,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h4
  have h5 := row real (⟨0,7,5,6,3⟩ : Rhombus) (by decide)
  change v 1+v 5-v 0-v 4 = v 8+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (6:ℝ)*h2 + (12:ℝ)*h3 + (-17:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-6:ℝ)*h3 + (7:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (7073098530417731527256626227414381613911184182823366544098514457928256, [3,1,4,7,9,13,12]),
  (7180860765603602243876399247166577175895048346571373180324532817044032, [3,1,4,7,9,13,12]),
  (8420990345544433562771044261405420928948741925475737591816575077130816, [3,1,4,7,9,13,12]),
  (10521358428200487035675582240771721583549924701185993610410099817128512, [3,1,4,7,12,9,13]),
  (6962647113641147644062173506257703899864983102987084308031738129228352, [3,1,4,7,9,13,12]),
  (948304955982739895261692454451406647688532792370817964576553049072192, [9,13,1,3,7,4,12]),
  (7903021534942753489392413876907481215816643331832815076740576635068992, [9,13,1,3,7,4,12]),
  (5321593477526915397426123470980415344723448673713747051959035521475136, [9,13,1,3,7,4,12]),
  (4343467722050090160126385548584137264879575924757128334037577682985536, [9,13,1,3,7,4,12]),
  (8663786011424815855594851004934096846237490238808446864418560793190976, [9,13,1,3,7,4,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit107 f v real
  · exact orbit109 f v real
  · exact orbit110 f v real
  · exact orbit111 f v real
  · exact orbit112 f v real
  · exact orbit125 f v real
  · exact orbit129 f v real
  · exact orbit130 f v real
  · exact orbit131 f v real
  · exact orbit132 f v real

end Erdos132.ThirteenExtremalSpectra03
#print axioms Erdos132.ThirteenExtremalSpectra03.calibrated
