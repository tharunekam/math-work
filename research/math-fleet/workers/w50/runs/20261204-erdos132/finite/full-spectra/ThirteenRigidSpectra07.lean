import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra07

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit098 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8049528847107172457780449414557691471434358474324288767318146687246912 f v) :
    Agrees v [1,7,4,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,8,9,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,8,9,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,9,1,2,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨3,7,6,9,11⟩ : Rhombus) (by decide)
  change v 0+v 6-v 1-v 2 = v 1+v 0-v 2-v 0 at h3
  have h4 := row real (⟨9,12,10,11,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 1-v 1 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨2,10,6,7,11⟩ : Rhombus) (by decide)
  change v 1+v 5-v 1-v 6 = v 0+v 3-v 2-v 0 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((1:ℕ):ℝ)*v 0=((1:ℕ):ℝ)*v 0
    rfl
  · change ((1:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((1:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1
  · change ((1:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-5/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (1/2:ℝ)*h4
  · change ((1:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((1:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3

private theorem orbit099 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8049441424103593440737664237432731729737348567577551471328068542472768 f v) :
    Agrees v [1,7,4,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,8,9,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,8,9,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,7,2,12,4⟩ : Rhombus) (by decide)
  change v 1+v 5-v 1-v 6 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,7,2,12,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,7,6,9,12⟩ : Rhombus) (by decide)
  change v 6+v 0-v 1-v 2 = v 1+v 0-v 2-v 0 at h4
  have h5 := row real (⟨3,5,4,9,6⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 3 = v 1+v 2-v 1-v 0 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((1:ℕ):ℝ)*v 0=((1:ℕ):ℝ)*v 0
    rfl
  · change ((1:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h3
  · change ((1:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1
  · change ((1:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((1:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((1:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h3 + (1:ℝ)*h4

private theorem orbit100 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19696217387814677781031720429613686709252918433701512547903794778808896 f v) :
    Agrees v [1,7,4,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,8,9,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,8,9,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,9,1,2,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨3,7,6,9,12⟩ : Rhombus) (by decide)
  change v 0+v 6-v 1-v 2 = v 1+v 0-v 2-v 0 at h3
  have h4 := row real (⟨0,10,1,8,11⟩ : Rhombus) (by decide)
  change v 3+v 5-v 1-v 1 = v 8+v 3-v 0-v 0 at h4
  have h5 := row real (⟨3,5,4,9,6⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 3 = v 1+v 2-v 1-v 0 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((1:ℕ):ℝ)*v 0=((1:ℕ):ℝ)*v 0
    rfl
  · change ((1:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((1:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1
  · change ((1:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((1:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h4
  · change ((1:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3

private theorem orbit101 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 6965285476770539002423281212133444454250386774823195097000848485327424 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,3,10,12,6⟩ : Rhombus) (by decide)
  change v 2+v 0-v 3-v 1 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,10,3,11,7⟩ : Rhombus) (by decide)
  change v 3+v 5-v 3-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨2,12,8,11,7⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 0+v 1-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit103 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1195541775274957983895859334966045032984180695920930256175879894671936 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,3,11,12,6⟩ : Rhombus) (by decide)
  change v 2+v 0-v 3-v 1 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 5 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨4,7,5,12,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 3-v 2 = v 1+v 3-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit104 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8528620947094668966444103241972039195241399987350867135986629725725248 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,4,12,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,2,4,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 5 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,12,7,11,8⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 0+v 1-v 3-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit106 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1465455945295661491567071285977643814766742134436026303078395682824768 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,5,6,10,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,3,12,9⟩ : Rhombus) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,3,11,12,6⟩ : Rhombus) (by decide)
  change v 2+v 0-v 3-v 1 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨4,7,5,12,10⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 3 = v 1+v 3-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h3 + (-6:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-9:ℝ)*h3

private theorem orbit108 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3635784324216796956487297401453076040852979397068543281881006742512192 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,10,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,11,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,5,6,10,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 8+v 2-v 2-v 2 at h3
  have h4 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨0,11,3,12,7⟩ : Rhombus) (by decide)
  change v 3+v 6-v 3-v 5 = v 8+v 1-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h2 + (-9:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h2 + (-9:ℝ)*h4

private theorem orbit113 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19054222705251037992949033308950649198157440928863307259166144523477568 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,11⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,9,4,10,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 5 = v 1+v 0-v 1-v 3 at h4
  have h5 := row real (⟨5,7,8,9,5⟩ : Rhombus) (by decide)
  change v 8+v 0-v 1-v 1 = v 2+v 3-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (-5:ℝ)*h2 + (-3:ℝ)*h4 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h3

private theorem orbit114 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1348225059384542506155316270865661513592544604227101133049508876067392 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,12,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,11⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 5 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,9,4,10,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 0-v 1-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (-3:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (8049528847107172457780449414557691471434358474324288767318146687246912, [1,7,4,3,9,12,13]),
  (8049441424103593440737664237432731729737348567577551471328068542472768, [1,7,4,3,9,12,13]),
  (19696217387814677781031720429613686709252918433701512547903794778808896, [1,7,4,3,9,12,13]),
  (6965285476770539002423281212133444454250386774823195097000848485327424, [3,1,4,7,9,12,13]),
  (1195541775274957983895859334966045032984180695920930256175879894671936, [3,1,4,7,9,12,13]),
  (8528620947094668966444103241972039195241399987350867135986629725725248, [3,1,4,7,9,12,13]),
  (1465455945295661491567071285977643814766742134436026303078395682824768, [3,1,4,7,9,13,12]),
  (3635784324216796956487297401453076040852979397068543281881006742512192, [3,1,4,7,9,13,12]),
  (19054222705251037992949033308950649198157440928863307259166144523477568, [3,1,4,7,9,13,12]),
  (1348225059384542506155316270865661513592544604227101133049508876067392, [3,1,4,7,9,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit098 f v real
  · exact orbit099 f v real
  · exact orbit100 f v real
  · exact orbit101 f v real
  · exact orbit103 f v real
  · exact orbit104 f v real
  · exact orbit106 f v real
  · exact orbit108 f v real
  · exact orbit113 f v real
  · exact orbit114 f v real

end Erdos132.ThirteenRigidSpectra07
#print axioms Erdos132.ThirteenRigidSpectra07.calibrated
