import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra10

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit147 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15105748591473373740959082017298260178197846091213503708612423496573504 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,8,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,4,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,12,2,9,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h3
  have h4 := row real (⟨2,12,5,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h4
  have h5 := row real (⟨3,8,4,10,3⟩ : Rhombus) (by decide)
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

private theorem orbit150 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1629143605325218673313071447295307926706736242531704096007151661425216 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨1,9,2,12,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 5-v 0-v 2 at h1
  have h2 := row real (⟨1,12,6,10,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h2
  have h3 := row real (⟨3,4,7,9,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 3-v 3 = v 1+v 1-v 3-v 5 at h3
  have h4 := row real (⟨3,8,4,11,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 4-v 1-v 6 at h4
  have h5 := row real (⟨3,4,7,9,7⟩ : Rhombus) (by decide)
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
    linear_combination (7:ℝ)*h0 + (13:ℝ)*h1 + (7:ℝ)*h2 + (11:ℝ)*h3 + (-7:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h2 + (10:ℝ)*h3 + (-4:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (12:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit153 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 107992124801414807995083761619007650691697510605021241113992934302272 f v) :
    Agrees v [3,9,12,4,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,6,11,12,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 0+v 3-v 4-v 5 at h1
  have h2 := row real (⟨7,11,9,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 3+v 4-v 4-v 5 at h2
  have h3 := row real (⟨7,12,9,10,3⟩ : Rhombus) (by decide)
  change v 4+v 3-v 5-v 6 = v 3+v 5-v 4-v 5 at h3
  have h4 := row real (⟨1,3,6,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨1,6,11,12,9⟩ : Rhombus) (by decide)
  change v 3+v 5-v 0-v 0 = v 0+v 3-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-3:ℝ)*h2 + (-3/2:ℝ)*h4 + (3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (-5:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h5

private theorem orbit154 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16088461035714470881355770727768507654020072811054560318672454749626944 f v) :
    Agrees v [3,9,12,4,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,10,12,10⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,12,7,10,2⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 0+v 5-v 3-v 5 at h2
  have h3 := row real (⟨2,12,7,10,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 4 = v 0+v 5-v 3-v 5 at h3
  have h4 := row real (⟨1,3,6,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨3,6,9,11,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 6 = v 1+v 3-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (9:ℝ)*h2 + (-9/2:ℝ)*h3 + (-3/2:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (6:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (12:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit155 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2342251648389698135627440335195393990830970400156400156169717475549760 f v) :
    Agrees v [3,9,12,4,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,10,12,10⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,7,11,12,2⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 0+v 3-v 4-v 5 at h2
  have h3 := row real (⟨2,12,7,10,2⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 0+v 5-v 3-v 5 at h3
  have h4 := row real (⟨1,4,9,12,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 1-v 5 = v 0+v 1-v 4-v 5 at h4
  have h5 := row real (⟨4,7,8,11,3⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 6 = v 1+v 3-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (9/2:ℝ)*h2 + (9/2:ℝ)*h3 + (-3/2:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (9:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit156 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1887874369452186162426260359323479668943683272468956755028146417148480 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,6,11,12,1⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 0+v 3-v 4-v 6 at h1
  have h2 := row real (⟨5,9,8,10,5⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h2
  have h3 := row real (⟨7,11,9,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 3+v 4-v 4-v 6 at h3
  have h4 := row real (⟨1,3,6,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨1,6,11,12,9⟩ : Rhombus) (by decide)
  change v 3+v 6-v 0-v 0 = v 0+v 3-v 4-v 6 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-3:ℝ)*h3 + (-3/2:ℝ)*h4 + (3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-6:ℝ)*h3 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (1:ℝ)*h3 + (1:ℝ)*h5

private theorem orbit157 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15640810583022788258358706041886500687778816140999563178806739464987200 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨5,9,8,10,5⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h1
  have h2 := row real (⟨2,4,7,11,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h2
  have h3 := row real (⟨3,9,6,10,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 4-v 4 = v 1+v 4-v 3-v 5 at h3
  have h4 := row real (⟨2,4,7,11,1⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 5 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨3,9,6,10,2⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 5 = v 1+v 4-v 3-v 5 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4 + (-9:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-9/2:ℝ)*h0 + (9/2:ℝ)*h2 + (15/2:ℝ)*h3 + (15/2:ℝ)*h4 + (-9:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (3/2:ℝ)*h2 + (5/2:ℝ)*h3 + (5/2:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h4 + (-6:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (6:ℝ)*h2 + (10:ℝ)*h3 + (7:ℝ)*h4 + (-12:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (-3:ℝ)*h1 + (3/2:ℝ)*h2 + (5/2:ℝ)*h3 + (-1/2:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit158 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 563420936592085297066356761986375405549867880101457623756906899022400 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨2,7,11,12,2⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 0+v 3-v 4-v 6 at h1
  have h2 := row real (⟨5,9,8,10,5⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h2
  have h3 := row real (⟨6,11,8,12,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 3+v 4-v 4-v 6 at h3
  have h4 := row real (⟨6,8,10,12,3⟩ : Rhombus) (by decide)
  change v 6+v 3-v 6-v 4 = v 3+v 4-v 5-v 6 at h4
  have h5 := row real (⟨1,4,9,12,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 6-v 1 = v 0+v 1-v 4-v 6 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (15/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-3:ℝ)*h3 + (3/2:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (5:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (8:ℝ)*h1 + (-1:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4

private theorem orbit159 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7873207554919097803789739421841962318729356068313239005361792353149504 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨5,8,9,10,5⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h1
  have h2 := row real (⟨1,3,6,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h2
  have h3 := row real (⟨3,6,9,12,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 5 = v 1+v 3-v 4-v 4 at h3
  have h4 := row real (⟨1,3,6,12,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 5 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨3,6,9,12,5⟩ : Rhombus) (by decide)
  change v 0+v 3-v 6-v 4 = v 1+v 3-v 4-v 4 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3/4:ℝ)*h0 + (9/2:ℝ)*h1 + (3/4:ℝ)*h2 + (3/4:ℝ)*h3 + (15/4:ℝ)*h4 + (-9/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-9/4:ℝ)*h0 + (9/2:ℝ)*h1 + (9/4:ℝ)*h2 + (-3/4:ℝ)*h3 + (21/4:ℝ)*h4 + (-9/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1/4:ℝ)*h0 + (3/2:ℝ)*h1 + (3/4:ℝ)*h2 + (-1/4:ℝ)*h3 + (7/4:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (3:ℝ)*h1 + (3/2:ℝ)*h2 + (1/2:ℝ)*h3 + (5/2:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4 + (-6:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1/4:ℝ)*h0 + (-3/2:ℝ)*h1 + (3/4:ℝ)*h2 + (-1/4:ℝ)*h3 + (-5/4:ℝ)*h4 + (-3/2:ℝ)*h5

private theorem orbit160 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11782347181578996339439933499836864137974618569438397109966726794945088 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨5,8,9,10,5⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h1
  have h2 := row real (⟨2,4,7,12,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h2
  have h3 := row real (⟨4,7,8,12,3⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 5 = v 1+v 3-v 4-v 4 at h3
  have h4 := row real (⟨2,4,7,12,1⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 5 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨4,7,8,12,5⟩ : Rhombus) (by decide)
  change v 0+v 3-v 6-v 4 = v 1+v 3-v 4-v 4 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3/4:ℝ)*h0 + (9/2:ℝ)*h1 + (3/4:ℝ)*h2 + (3/4:ℝ)*h3 + (15/4:ℝ)*h4 + (-9/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-9/4:ℝ)*h0 + (9/2:ℝ)*h1 + (9/4:ℝ)*h2 + (-3/4:ℝ)*h3 + (21/4:ℝ)*h4 + (-9/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1/4:ℝ)*h0 + (3/2:ℝ)*h1 + (3/4:ℝ)*h2 + (-1/4:ℝ)*h3 + (7/4:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (3:ℝ)*h1 + (3/2:ℝ)*h2 + (1/2:ℝ)*h3 + (5/2:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4 + (-6:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1/4:ℝ)*h0 + (-3/2:ℝ)*h1 + (3/4:ℝ)*h2 + (-1/4:ℝ)*h3 + (-5/4:ℝ)*h4 + (-3/2:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (15105748591473373740959082017298260178197846091213503708612423496573504, [13,3,7,1,9,4,12]),
  (1629143605325218673313071447295307926706736242531704096007151661425216, [13,3,7,1,9,4,12]),
  (107992124801414807995083761619007650691697510605021241113992934302272, [3,9,12,4,7,1,13]),
  (16088461035714470881355770727768507654020072811054560318672454749626944, [3,9,12,4,7,1,13]),
  (2342251648389698135627440335195393990830970400156400156169717475549760, [3,9,12,4,7,1,13]),
  (1887874369452186162426260359323479668943683272468956755028146417148480, [3,9,12,4,7,13,1]),
  (15640810583022788258358706041886500687778816140999563178806739464987200, [3,9,12,4,7,13,1]),
  (563420936592085297066356761986375405549867880101457623756906899022400, [3,9,12,4,7,13,1]),
  (7873207554919097803789739421841962318729356068313239005361792353149504, [3,9,12,4,7,13,1]),
  (11782347181578996339439933499836864137974618569438397109966726794945088, [3,9,12,4,7,13,1])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit147 f v real
  · exact orbit150 f v real
  · exact orbit153 f v real
  · exact orbit154 f v real
  · exact orbit155 f v real
  · exact orbit156 f v real
  · exact orbit157 f v real
  · exact orbit158 f v real
  · exact orbit159 f v real
  · exact orbit160 f v real

end Erdos132.ThirteenRigidSpectra10
#print axioms Erdos132.ThirteenRigidSpectra10.calibrated
