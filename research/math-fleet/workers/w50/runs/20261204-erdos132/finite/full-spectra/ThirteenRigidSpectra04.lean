import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra04

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit053 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11768481252426379247952007303769661629521091130002021936862650559955008 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,7,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,7,8,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,12,8,11,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨5,11,8,10,3⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 0 = v 0+v 3-v 3-v 4 at h4
  have h5 := row real (⟨1,9,4,6,11⟩ : Rhombus) (by decide)
  change v 6+v 0-v 5-v 0 = v 0+v 4-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (5:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (7:ℝ)*h4

private theorem orbit054 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7441396638670614726079817086860514431800557011237114309641640887255104 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨1,9,4,6,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 4-v 0-v 2 at h1
  have h2 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h2
  have h3 := row real (⟨5,11,8,10,3⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 0 = v 0+v 3-v 3-v 4 at h3
  have h4 := row real (⟨1,9,4,6,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 3-v 3 = v 0+v 4-v 0-v 2 at h4
  have h5 := row real (⟨1,9,4,6,11⟩ : Rhombus) (by decide)
  change v 6+v 0-v 5-v 0 = v 0+v 4-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (7:ℝ)*h3 + (4:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h3 + (2:ℝ)*h4

private theorem orbit056 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4587012284733660382632963514401206302063628368562142217007840788807744 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,9,10,11,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 5 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨0,9,10,11,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨1,6,4,10,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 0+v 2-v 0-v 4 at h3
  have h4 := row real (⟨4,12,8,10,3⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 0 = v 0+v 3-v 3-v 4 at h4
  have h5 := row real (⟨0,9,10,11,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 2-v 2 = v 8+v 4-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (12:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h3 + (7:ℝ)*h4 + (-2:ℝ)*h5

private theorem orbit063 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9505531965942717665949622121101741806348340579541721916301254012239936 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,8,11,12,10⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,11,9,12,9⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 3-v 4-v 3 at h4
  have h5 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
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
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (12:ℝ)*h2 + (12:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (13:ℝ)*h2 + (-7:ℝ)*h3 + (13:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit064 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16729111030969520365794309135772871886469426687449479037643863144071232 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h4
  have h5 := row real (⟨4,11,7,12,1⟩ : Rhombus) (by decide)
  change v 3+v 6-v 0-v 2 = v 0+v 3-v 2-v 3 at h5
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
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit065 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10690082974313999044482109585086483600362830719264665978356293966561344 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,7,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,7,8,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,12,8,11,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,12,8,11,10⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 8+v 3-v 3-v 3 at h4
  have h5 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (12:ℝ)*h2 + (12:ℝ)*h3 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (13:ℝ)*h2 + (13:ℝ)*h3 + (-7:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit067 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9709401753071685209821866583944716427443539083380295155725517208485952 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,10,9,11,9⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,9,4,6,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 4-v 0-v 2 at h2
  have h3 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h4
  have h5 := row real (⟨5,12,8,11,3⟩ : Rhombus) (by decide)
  change v 3+v 6-v 4-v 0 = v 0+v 3-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h3 + (9:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (7:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h3 + (12:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (-7:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit068 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 6054653854828560275419875085301449422091246069191747962339413470019648 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h4
  have h5 := row real (⟨1,9,11,12,3⟩ : Rhombus) (by decide)
  change v 4+v 3-v 3-v 0 = v 0+v 4-v 6-v 3 at h5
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
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit069 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17269991665149448422694565190307624767112422531432901290958154852008000 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,7,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,7,8,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 1+v 2-v 2-v 5 at h3
  have h4 := row real (⟨4,8,6,9,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 3-v 2-v 4 at h4
  have h5 := row real (⟨5,6,11,12,3⟩ : Rhombus) (by decide)
  change v 3+v 2-v 3-v 0 = v 0+v 2-v 6-v 3 at h5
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
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit071 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 20019906230019480693412303437382269041419695803105193977371500541968448 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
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

def profiles : List (ℕ × List ℕ) := [
  (11768481252426379247952007303769661629521091130002021936862650559955008, [7,9,3,1,4,12,13]),
  (7441396638670614726079817086860514431800557011237114309641640887255104, [7,9,3,1,4,12,13]),
  (4587012284733660382632963514401206302063628368562142217007840788807744, [7,9,3,1,4,12,13]),
  (9505531965942717665949622121101741806348340579541721916301254012239936, [7,9,3,1,4,12,13]),
  (16729111030969520365794309135772871886469426687449479037643863144071232, [7,9,3,1,4,12,13]),
  (10690082974313999044482109585086483600362830719264665978356293966561344, [7,9,3,1,4,12,13]),
  (9709401753071685209821866583944716427443539083380295155725517208485952, [7,9,3,1,4,12,13]),
  (6054653854828560275419875085301449422091246069191747962339413470019648, [7,9,3,1,4,12,13]),
  (17269991665149448422694565190307624767112422531432901290958154852008000, [7,9,3,1,4,12,13]),
  (20019906230019480693412303437382269041419695803105193977371500541968448, [7,9,3,1,4,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit053 f v real
  · exact orbit054 f v real
  · exact orbit056 f v real
  · exact orbit063 f v real
  · exact orbit064 f v real
  · exact orbit065 f v real
  · exact orbit067 f v real
  · exact orbit068 f v real
  · exact orbit069 f v real
  · exact orbit071 f v real

end Erdos132.ThirteenRigidSpectra04
#print axioms Erdos132.ThirteenRigidSpectra04.calibrated
