import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra01

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit049 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7079137177325514696112807878472367847933772215348803452264141273235520 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨1,2,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 4-v 4 = v 0+v 0-v 1-v 3 at h4
  have h5 := row real (⟨1,2,3,8,10⟩ : Rhombus) (by decide)
  change v 6+v 3-v 0-v 2 = v 0+v 0-v 1-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (16:ℝ)*h0 + (-1:ℝ)*h1 + (-8:ℝ)*h2 + (3:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (10:ℝ)*h1 + (-11:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h5

private theorem orbit051 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15165434530880470857865440758011015248570716048180448369294309862211648 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,11⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,7,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 1 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,2,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 4-v 4 = v 0+v 0-v 1-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-6:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (-4:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-2:ℝ)*h1 + (-6:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4

private theorem orbit052 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13925276989012208438832156681925223098623938301340992558871299861577792 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,11⟩ : Rhombus) (by decide)
  change v 3+v 6-v 0-v 4 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,2,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 4-v 4 = v 0+v 0-v 1-v 3 at h5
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
    linear_combination (16:ℝ)*h0 + (-1:ℝ)*h1 + (-8:ℝ)*h2 + (3:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4

private theorem orbit055 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1580991408238228887662513798835004971766734821931738952889028955406400 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨0,9,10,11,1⟩ : Rhombus) (by decide)
  change v 0+v 2-v 3-v 6 = v 8+v 4-v 4-v 4 at h4
  have h5 := row real (⟨0,9,10,11,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 5 = v 8+v 4-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-15:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h3 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h3 + (-7:ℝ)*h4

private theorem orbit057 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 718062078929933502071341829577136651650373655172662461665078032269376 f v) :
    Agrees v [7,9,3,1,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,2,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 6-v 4-v 4 = v 0+v 0-v 1-v 3 at h5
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
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (16:ℝ)*h0 + (-1:ℝ)*h1 + (-8:ℝ)*h2 + (3:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit058 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13227477329274052359490048658760254269006133049695763269376792706220096 f v) :
    Agrees v [7,9,3,1,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,7,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 1 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨0,7,8,12,10⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 8+v 2-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-6:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-2:ℝ)*h1 + (-6:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-11:ℝ)*h1 + (2:ℝ)*h2 + (7:ℝ)*h3 + (3:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit059 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10801082131239106031928775516704763859811570358660998509359362386493504 f v) :
    Agrees v [7,9,3,1,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,2,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 6-v 4-v 4 = v 0+v 0-v 1-v 3 at h5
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
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (16:ℝ)*h0 + (-1:ℝ)*h1 + (-8:ℝ)*h2 + (3:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit060 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2605258341211533527043214759056805119814002836672939651583504389046336 f v) :
    Agrees v [7,9,3,1,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,7,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 1 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨0,7,8,12,10⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 8+v 2-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-6:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-2:ℝ)*h1 + (-6:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-11:ℝ)*h1 + (2:ℝ)*h2 + (7:ℝ)*h3 + (3:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit061 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22892605044205539083275056044830416300207741399694607665125621383102528 f v) :
    Agrees v [7,9,3,1,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,9,11,12,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 1 = v 8+v 4-v 4-v 4 at h4
  have h5 := row real (⟨0,9,11,12,11⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 6 = v 8+v 4-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-3:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-5:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-4:ℝ)*h1 + (-6:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-15:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit062 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17391087636631870393412729392418071900604044594494172258096898126708800 f v) :
    Agrees v [7,9,3,1,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 3-v 0-v 4 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨1,2,3,8,1⟩ : Rhombus) (by decide)
  change v 8+v 6-v 4-v 4 = v 0+v 0-v 1-v 3 at h4
  have h5 := row real (⟨1,2,3,8,9⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 3 = v 0+v 0-v 1-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-5:ℝ)*h1 + (8:ℝ)*h2 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-2:ℝ)*h1 + (-8:ℝ)*h2 + (7:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (-4:ℝ)*h1 + (-2:ℝ)*h2 + (7:ℝ)*h4 + (-3:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (7079137177325514696112807878472367847933772215348803452264141273235520, [7,9,3,1,4,12,13]),
  (15165434530880470857865440758011015248570716048180448369294309862211648, [7,9,3,1,4,12,13]),
  (13925276989012208438832156681925223098623938301340992558871299861577792, [7,9,3,1,4,12,13]),
  (1580991408238228887662513798835004971766734821931738952889028955406400, [7,9,3,1,4,12,13]),
  (718062078929933502071341829577136651650373655172662461665078032269376, [7,9,3,1,4,13,12]),
  (13227477329274052359490048658760254269006133049695763269376792706220096, [7,9,3,1,4,13,12]),
  (10801082131239106031928775516704763859811570358660998509359362386493504, [7,9,3,1,4,13,12]),
  (2605258341211533527043214759056805119814002836672939651583504389046336, [7,9,3,1,4,13,12]),
  (22892605044205539083275056044830416300207741399694607665125621383102528, [7,9,3,1,4,13,12]),
  (17391087636631870393412729392418071900604044594494172258096898126708800, [7,9,3,1,4,13,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit049 f v real
  · exact orbit051 f v real
  · exact orbit052 f v real
  · exact orbit055 f v real
  · exact orbit057 f v real
  · exact orbit058 f v real
  · exact orbit059 f v real
  · exact orbit060 f v real
  · exact orbit061 f v real
  · exact orbit062 f v real

end Erdos132.ThirteenExtremalSpectra01
#print axioms Erdos132.ThirteenExtremalSpectra01.calibrated
