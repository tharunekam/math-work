import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra05

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit072 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3628258653178113690947970093280342576636436376664801085340145028759616 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,7,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,7,8,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,11,5,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 6-v 0-v 5 at h3
  have h4 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h4
  have h5 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (12:ℝ)*h2 + (7:ℝ)*h4 + (12:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (13:ℝ)*h2 + (-7:ℝ)*h3 + (7:ℝ)*h4 + (13:ℝ)*h5

private theorem orbit074 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7079092324822391610166395187124618038609670668631748951876779698094144 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨1,9,4,6,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 4-v 0-v 2 at h1
  have h2 := row real (⟨1,11,9,12,9⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 6-v 4-v 6 at h2
  have h3 := row real (⟨2,11,5,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 6-v 0-v 5 at h3
  have h4 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h4
  have h5 := row real (⟨1,9,4,6,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 3-v 3 = v 0+v 4-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (8:ℝ)*h1 + (12:ℝ)*h2 + (7:ℝ)*h4 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (11:ℝ)*h1 + (13:ℝ)*h2 + (-7:ℝ)*h3 + (7:ℝ)*h4 + (2:ℝ)*h5

private theorem orbit075 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 20992149305849928597437223777587798827234801770400823359561741785169984 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,6,7,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h4
  have h5 := row real (⟨1,4,6,10,11⟩ : Rhombus) (by decide)
  change v 6+v 0-v 1-v 5 = v 0+v 0-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (12:ℝ)*h2 + (7:ℝ)*h3 + (12:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit076 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1580948200536685963471231906445436462751861974517640938602154481483840 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨1,9,4,6,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 4-v 0-v 2 at h1
  have h2 := row real (⟨1,12,4,10,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 6-v 0-v 5 at h2
  have h3 := row real (⟨3,6,7,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h4
  have h5 := row real (⟨1,9,4,6,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 3-v 3 = v 0+v 4-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h4 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h4 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h4 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (8:ℝ)*h1 + (7:ℝ)*h3 + (12:ℝ)*h4 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (11:ℝ)*h1 + (-7:ℝ)*h2 + (7:ℝ)*h3 + (13:ℝ)*h4 + (2:ℝ)*h5

private theorem orbit078 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22171907862013669063025066674941625455680134123997536818507986716397632 f v) :
    Agrees v [13,4,9,7,3,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,11,12,11⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 8+v 4-v 6-v 6 at h0
  have h1 := row real (⟨0,10,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨1,9,7,10,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 0+v 3-v 3-v 5 at h2
  have h3 := row real (⟨2,7,4,5,4⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 3-v 0-v 1 at h3
  have h4 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 1+v 3-v 3-v 4 at h4
  have h5 := row real (⟨1,9,7,10,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 3 = v 0+v 3-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (9:ℝ)*h2 + (13:ℝ)*h3 + (-12:ℝ)*h4 + (-13:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (7:ℝ)*h1 + (7:ℝ)*h2 + (-13:ℝ)*h3 + (8:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (9:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (12:ℝ)*h2 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h4

private theorem orbit080 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18774728504895406899880937667472589837936982420179541922960356506669120 f v) :
    Agrees v [13,4,9,7,3,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,11,12,11⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,10,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 3-v 0-v 4 at h1
  have h2 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 1+v 3-v 3-v 4 at h2
  have h3 := row real (⟨1,10,4,8,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 4-v 3 = v 0+v 3-v 0-v 4 at h3
  have h4 := row real (⟨5,6,9,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 4-v 2 = v 1+v 2-v 3-v 3 at h4
  have h5 := row real (⟨2,5,6,10,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 6 = v 0+v 1-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (8:ℝ)*h1 + (-5:ℝ)*h2 + (-4:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (7/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-9:ℝ)*h3 + (-13/2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-7:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (5/2:ℝ)*h0 + (-17/2:ℝ)*h1 + (9/2:ℝ)*h2 + (-12:ℝ)*h3 + (-13/2:ℝ)*h4 + (-13:ℝ)*h5

private theorem orbit084 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18711289100461073396427558519608867006833570521372903773505872737141312 f v) :
    Agrees v [3,9,7,4,1,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 5-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 4-v 4-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,10,11,12,2⟩ : Rhombus) (by decide)
  change v 0+v 2-v 6-v 4 = v 0+v 4-v 2-v 4 at h4
  have h5 := row real (⟨5,6,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 0 = v 0+v 2-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit085 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13117073848595830605862188872211350738201887507524672579110272974258752 f v) :
    Agrees v [3,9,7,4,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 4-v 4-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,11,10,12,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 4-v 2 = v 0+v 2-v 4-v 5 at h4
  have h5 := row real (⟨5,6,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 0 = v 0+v 2-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

private theorem orbit086 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23633975608074398036845789629755858301165276715811216030907774756520512 f v) :
    Agrees v [3,9,7,4,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 4-v 4-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 0 = v 0+v 2-v 2-v 3 at h4
  have h5 := row real (⟨3,9,6,11,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 5 = v 1+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-9:ℝ)*h3 + (1:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

private theorem orbit087 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11930629279372015189530230634880979568799371244256046104329576778367552 f v) :
    Agrees v [3,9,7,4,13,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 5-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 6-v 6-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,12,10,11,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 6 = v 0+v 4-v 4-v 2 at h4
  have h5 := row real (⟨5,6,7,9,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 0 = v 0+v 2-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((13:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (3628258653178113690947970093280342576636436376664801085340145028759616, [7,9,3,1,4,12,13]),
  (7079092324822391610166395187124618038609670668631748951876779698094144, [7,9,3,1,4,12,13]),
  (20992149305849928597437223777587798827234801770400823359561741785169984, [7,9,3,1,4,12,13]),
  (1580948200536685963471231906445436462751861974517640938602154481483840, [7,9,3,1,4,12,13]),
  (22171907862013669063025066674941625455680134123997536818507986716397632, [13,4,9,7,3,12,1]),
  (18774728504895406899880937667472589837936982420179541922960356506669120, [13,4,9,7,3,1,12]),
  (18711289100461073396427558519608867006833570521372903773505872737141312, [3,9,7,4,1,12,13]),
  (13117073848595830605862188872211350738201887507524672579110272974258752, [3,9,7,4,1,13,12]),
  (23633975608074398036845789629755858301165276715811216030907774756520512, [3,9,7,4,1,13,12]),
  (11930629279372015189530230634880979568799371244256046104329576778367552, [3,9,7,4,13,12,1])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit072 f v real
  · exact orbit074 f v real
  · exact orbit075 f v real
  · exact orbit076 f v real
  · exact orbit078 f v real
  · exact orbit080 f v real
  · exact orbit084 f v real
  · exact orbit085 f v real
  · exact orbit086 f v real
  · exact orbit087 f v real

end Erdos132.ThirteenRigidSpectra05
#print axioms Erdos132.ThirteenRigidSpectra05.calibrated
