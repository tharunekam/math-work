import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra15

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit209 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7827665822411503877295608427146280755388632184711631818149025702294592 f v) :
    Agrees v [3,1,7,4,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 5-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,6,5,8,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 2-v 3 = v 1+v 2-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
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
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit210 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16461575584957986039477009032858467594427387939721313263059282013533248 f v) :
    Agrees v [3,1,7,4,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 5-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,6,5,8,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 2-v 3 = v 1+v 2-v 3-v 1 at h4
  have h5 := row real (⟨2,9,7,8,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 0-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h4 + (1:ℝ)*h5

private theorem orbit211 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18133341784478019936176371500970856112588776661066586650265913018627136 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,5,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 6 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,7,5,10,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨1,8,4,12,6⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 5 = v 0+v 1-v 2-v 1 at h4
  have h5 := row real (⟨0,7,5,10,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 0-v 0 = v 8+v 3-v 3-v 3 at h5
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
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit212 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3579148510645606585689275052360383496235103225145013999566973865636928 f v) :
    Agrees v [3,1,7,4,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,5,10,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 6 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,7,5,10,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,9,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 1-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,11⟩ : Rhombus) (by decide)
  change v 4+v 0-v 6-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,6,5,8,11⟩ : Rhombus) (by decide)
  change v 5+v 1-v 2-v 3 = v 1+v 2-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4

private theorem orbit217 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3577403999808978140450002548325830524181062052006654249595815565308992 f v) :
    Agrees v [13,4,3,7,12,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,10,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,11,4,7,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨1,5,2,9,2⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 3-v 0-v 1 at h2
  have h3 := row real (⟨2,5,8,10,8⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 0+v 3-v 3-v 4 at h3
  have h4 := row real (⟨3,8,5,7,5⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 1+v 3-v 3-v 2 at h4
  have h5 := row real (⟨4,10,7,11,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 4-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h3 + (-4:ℝ)*h4 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h1 + (3:ℝ)*h3 + (-3:ℝ)*h4 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (5:ℝ)*h1 + (-13:ℝ)*h2 + (7:ℝ)*h3 + (-7:ℝ)*h4 + (5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (3:ℝ)*h1 + (12:ℝ)*h3 + (-12:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (9:ℝ)*h3 + (-9:ℝ)*h4 + (12:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h3 + (12:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit218 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18779412408703252229634165006290180530219173080914777108278432125006912 f v) :
    Agrees v [13,4,3,7,1,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,3,10,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,9,3,10,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 0-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨3,8,5,7,5⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 1+v 3-v 3-v 2 at h2
  have h3 := row real (⟨1,5,2,9,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 1 = v 0+v 3-v 0-v 1 at h3
  have h4 := row real (⟨3,8,5,7,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 4-v 4 = v 1+v 3-v 3-v 2 at h4
  have h5 := row real (⟨1,5,2,9,11⟩ : Rhombus) (by decide)
  change v 2+v 6-v 5-v 2 = v 0+v 3-v 0-v 1 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h1 + (-2:ℝ)*h2 + (-4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (3:ℝ)*h2 + (-7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (6:ℝ)*h2 + (-1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (31:ℝ)*h1 + (-11:ℝ)*h2 + (-9:ℝ)*h3 + (-10:ℝ)*h4 + (-13:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (24:ℝ)*h1 + (-6:ℝ)*h2 + (-12:ℝ)*h3 + (-9:ℝ)*h4

private theorem orbit220 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5787275045633319797875184809414218128635557022984816635027701151413312 f v) :
    Agrees v [13,4,3,7,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,3,10,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 6 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,11,4,7,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,9,3,10,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 0-v 3 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨3,8,5,7,5⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 1+v 3-v 3-v 2 at h3
  have h4 := row real (⟨1,5,2,9,3⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 1 = v 0+v 3-v 0-v 1 at h4
  have h5 := row real (⟨3,8,5,7,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 5-v 5 = v 1+v 3-v 3-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h2 + (-2:ℝ)*h3 + (-4:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h2 + (5:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (3:ℝ)*h3 + (-7:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h1 + (18:ℝ)*h2 + (15:ℝ)*h3 + (-9:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (6:ℝ)*h3 + (-1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (24:ℝ)*h2 + (-6:ℝ)*h3 + (-12:ℝ)*h4 + (-9:ℝ)*h5

private theorem orbit221 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18240318376175333500393514358471562518626355733859689833112231714862144 f v) :
    Agrees v [13,4,3,7,1,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,5,2,9,2⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 3-v 0-v 1 at h0
  have h1 := row real (⟨3,8,5,7,5⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 1+v 3-v 3-v 2 at h1
  have h2 := row real (⟨1,5,2,9,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 1 = v 0+v 3-v 0-v 1 at h2
  have h3 := row real (⟨3,8,5,7,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 4-v 4 = v 1+v 3-v 3-v 2 at h3
  have h4 := row real (⟨1,5,2,9,11⟩ : Rhombus) (by decide)
  change v 2+v 6-v 5-v 2 = v 0+v 3-v 0-v 1 at h4
  have h5 := row real (⟨3,7,5,12,6⟩ : Rhombus) (by decide)
  change v 5+v 1-v 3-v 3 = v 1+v 2-v 3-v 4 at h5
  simp only [zero] at h0 h1 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (-2:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-7:ℝ)*h2 + (-2:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-4:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (2:ℝ)*h1 + (-9:ℝ)*h2 + (3:ℝ)*h3 + (13:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (7:ℝ)*h1 + (-12:ℝ)*h2 + (4:ℝ)*h3 + (13:ℝ)*h4 + (13:ℝ)*h5

private theorem orbit223 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 877298194158922696839394041541821057827146948138321160570192253269056 f v) :
    Agrees v [13,4,3,7,1,12,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,3,9,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨1,5,2,9,2⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 3-v 0-v 1 at h1
  have h2 := row real (⟨2,5,8,11,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 3-v 3-v 5 at h2
  have h3 := row real (⟨3,8,5,7,5⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 1+v 3-v 3-v 2 at h3
  have h4 := row real (⟨1,5,2,9,3⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 1 = v 0+v 3-v 0-v 1 at h4
  have h5 := row real (⟨1,5,2,9,12⟩ : Rhombus) (by decide)
  change v 2+v 5-v 6-v 2 = v 0+v 3-v 0-v 1 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (8:ℝ)*h1 + (-1:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-3:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-6:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (11:ℝ)*h1 + (10:ℝ)*h2 + (-11:ℝ)*h3 + (1:ℝ)*h4 + (-13:ℝ)*h5

private theorem orbit227 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3937882424830757902149541752330561124945352038899131659421907103626304 f v) :
    Agrees v [3,12,9,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,4,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,2,4⟩ : Rhombus) (by decide)
  change v 2+v 0-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,2,5⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,1,2,7⟩ : Rhombus) (by decide)
  change v 4+v 6-v 4-v 3 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,7,9,10,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (7827665822411503877295608427146280755388632184711631818149025702294592, [3,1,7,4,9,12,13]),
  (16461575584957986039477009032858467594427387939721313263059282013533248, [3,1,7,4,9,12,13]),
  (18133341784478019936176371500970856112588776661066586650265913018627136, [3,1,7,4,9,13,12]),
  (3579148510645606585689275052360383496235103225145013999566973865636928, [3,1,7,4,9,13,12]),
  (3577403999808978140450002548325830524181062052006654249595815565308992, [13,4,3,7,12,9,1]),
  (18779412408703252229634165006290180530219173080914777108278432125006912, [13,4,3,7,1,9,12]),
  (5787275045633319797875184809414218128635557022984816635027701151413312, [13,4,3,7,9,1,12]),
  (18240318376175333500393514358471562518626355733859689833112231714862144, [13,4,3,7,1,9,12]),
  (877298194158922696839394041541821057827146948138321160570192253269056, [13,4,3,7,1,12,9]),
  (3937882424830757902149541752330561124945352038899131659421907103626304, [3,12,9,4,7,13,1])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit209 f v real
  · exact orbit210 f v real
  · exact orbit211 f v real
  · exact orbit212 f v real
  · exact orbit217 f v real
  · exact orbit218 f v real
  · exact orbit220 f v real
  · exact orbit221 f v real
  · exact orbit223 f v real
  · exact orbit227 f v real

end Erdos132.ThirteenRigidSpectra15
#print axioms Erdos132.ThirteenRigidSpectra15.calibrated
