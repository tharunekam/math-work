import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra22

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit291 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11500317127988853415787933816551276288364160130137572367891081740788808 f v) :
    Agrees v [4,13,7,3,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,1,10,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 6 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,7,1,10,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨1,8,5,6,5⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 0+v 2-v 2-v 3 at h2
  have h3 := row real (⟨2,5,3,7,1⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 0 = v 1+v 2-v 1-v 0 at h3
  have h4 := row real (⟨1,8,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 0+v 2-v 2-v 3 at h4
  have h5 := row real (⟨4,8,7,9,1⟩ : Rhombus) (by decide)
  change v 4+v 3-v 0-v 2 = v 2+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (2:ℝ)*h2 + (4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4 + (2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0

private theorem orbit292 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12780940922751131707309879054718843066255939018514350861848304135808072 f v) :
    Agrees v [4,13,7,3,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,1,10,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 6 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,7,1,10,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨1,8,5,6,5⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 0+v 2-v 2-v 3 at h2
  have h3 := row real (⟨2,5,3,7,1⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 0 = v 1+v 2-v 1-v 0 at h3
  have h4 := row real (⟨1,8,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 0+v 2-v 2-v 3 at h4
  have h5 := row real (⟨4,8,7,9,1⟩ : Rhombus) (by decide)
  change v 4+v 3-v 0-v 2 = v 2+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (2:ℝ)*h2 + (4:ℝ)*h3 + (3:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4 + (2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0

private theorem orbit293 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13979193166153472456190055765072200824366329619339819825928317573280840 f v) :
    Agrees v [7,13,4,1,9,3,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,5,12,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨1,4,5,9,5⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 0+v 2-v 3-v 0 at h1
  have h2 := row real (⟨4,8,6,12,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 5-v 0-v 3 at h2
  have h3 := row real (⟨5,7,6,11,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 4 = v 3+v 4-v 0-v 0 at h3
  have h4 := row real (⟨1,4,5,9,10⟩ : Rhombus) (by decide)
  change v 5+v 6-v 5-v 4 = v 0+v 2-v 3-v 0 at h4
  have h5 := row real (⟨4,5,8,12,3⟩ : Rhombus) (by decide)
  change v 1+v 0-v 0-v 6 = v 2+v 3-v 5-v 3 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (-23/2:ℝ)*h1 + (-5/2:ℝ)*h2 + (-7/2:ℝ)*h3 + (7:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-4:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (3/2:ℝ)*h2 + (-7/2:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (-11/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-7/2:ℝ)*h3 + (7:ℝ)*h4

private theorem orbit294 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2335445360683729272087062554201699048818120738280254970470553569211464 f v) :
    Agrees v [7,13,4,1,9,3,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,10,12,10⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 5 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,5,10,12,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 0 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,5,10,12,4⟩ : Rhombus) (by decide)
  change v 2+v 5-v 0-v 3 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨1,8,2,10,5⟩ : Rhombus) (by decide)
  change v 5+v 3-v 0-v 3 = v 0+v 5-v 1-v 3 at h3
  have h4 := row real (⟨1,4,5,9,11⟩ : Rhombus) (by decide)
  change v 5+v 6-v 5-v 4 = v 0+v 2-v 3-v 0 at h4
  have h5 := row real (⟨4,5,8,12,3⟩ : Rhombus) (by decide)
  change v 1+v 0-v 0-v 6 = v 2+v 3-v 5-v 3 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h1 + (-5:ℝ)*h2 + (7:ℝ)*h3 + (-7:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (5:ℝ)*h1 + (-2:ℝ)*h2 + (7:ℝ)*h3 + (-7:ℝ)*h5

private theorem orbit295 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13865142044655617035734968023003362810604138825880505721758062782526536 f v) :
    Agrees v [12,7,3,9,1,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,4,6,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,6,4,11,2⟩ : Rhombus) (by decide)
  change v 1+v 4-v 1-v 5 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨0,6,4,11,5⟩ : Rhombus) (by decide)
  change v 3+v 2-v 2-v 0 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,6,4,11,9⟩ : Rhombus) (by decide)
  change v 5+v 4-v 4-v 1 = v 8+v 2-v 2-v 2 at h3
  have h4 := row real (⟨1,2,8,10,1⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 0+v 1-v 1-v 6 at h4
  have h5 := row real (⟨2,9,6,8,2⟩ : Rhombus) (by decide)
  change v 8+v 2-v 4-v 4 = v 1+v 5-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-8:ℝ)*h1 + (7:ℝ)*h2 + (-12:ℝ)*h3 + (-4:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (1:ℝ)*h2 + (-4:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-8:ℝ)*h1 + (4:ℝ)*h2 + (-4:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (1:ℝ)*h2 + (12:ℝ)*h4 + (-4:ℝ)*h5

private theorem orbit296 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3674288784883966434056318754726241637585829978394713709965208699614280 f v) :
    Agrees v [12,7,3,9,1,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,4,6,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,5,4,6,11⟩ : Rhombus) (by decide)
  change v 3+v 3-v 0-v 2 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨1,2,8,10,1⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 0+v 1-v 1-v 6 at h2
  have h3 := row real (⟨2,9,6,8,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 1+v 5-v 2-v 1 at h3
  have h4 := row real (⟨3,7,4,9,4⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 1+v 4-v 2-v 5 at h4
  have h5 := row real (⟨2,9,6,8,2⟩ : Rhombus) (by decide)
  change v 8+v 2-v 4-v 4 = v 1+v 5-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (-8:ℝ)*h3 + (-12:ℝ)*h4 + (-4:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1
  · change ((12:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h1
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h3 + (-4:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1 + (-8:ℝ)*h3 + (-4:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (12:ℝ)*h2 + (4:ℝ)*h3 + (-4:ℝ)*h5

private theorem orbit297 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15758731159498251203398389515813853675748793621739885574145312393671752 f v) :
    Agrees v [3,13,4,9,7,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,7,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,10,4,8,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨1,10,5,7,5⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 0+v 5-v 3-v 0 at h2
  have h3 := row real (⟨2,9,6,10,6⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 1+v 4-v 4-v 5 at h3
  have h4 := row real (⟨4,7,6,12,4⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 0-v 4-v 6 at h4
  have h5 := row real (⟨4,9,6,7,6⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 2+v 4-v 4-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h5

private theorem orbit298 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 647079562774407912588447223336506501874689983837170577456332199264392 f v) :
    Agrees v [7,12,4,3,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,7,8,12,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 3 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨0,7,8,12,2⟩ : Rhombus) (by decide)
  change v 1+v 0-v 0-v 5 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨0,7,8,12,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 4-v 4-v 4 at h3
  have h4 := row real (⟨0,7,8,12,6⟩ : Rhombus) (by decide)
  change v 3+v 2-v 4-v 0 = v 8+v 4-v 4-v 4 at h4
  have h5 := row real (⟨5,7,6,11,12⟩ : Rhombus) (by decide)
  change v 6+v 4-v 0-v 0 = v 0+v 4-v 3-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3 + (12:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (5:ℝ)*h1 + (-7:ℝ)*h2 + (-8:ℝ)*h3 + (13:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h1 + (-3/2:ℝ)*h3 + (-3/2:ℝ)*h4 + (7/2:ℝ)*h5

private theorem orbit299 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8485969145587556742287563477907669365417253552938733299699290588938376 f v) :
    Agrees v [7,12,4,3,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨1,3,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 0-v 4 at h1
  have h2 := row real (⟨1,8,6,9,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 4-v 3-v 2 at h2
  have h3 := row real (⟨2,4,5,11,2⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 1+v 0-v 0-v 5 at h3
  have h4 := row real (⟨3,5,8,11,2⟩ : Rhombus) (by decide)
  change v 2+v 4-v 0-v 4 = v 2+v 0-v 4-v 5 at h4
  have h5 := row real (⟨1,3,5,8,11⟩ : Rhombus) (by decide)
  change v 1+v 3-v 3-v 6 = v 0+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-6:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h1 + (5:ℝ)*h2 + (1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (-2:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (2:ℝ)*h3 + (5:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h2 + (-4:ℝ)*h3 + (4:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit301 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3966930231075893032728483477737573950267562275301525679229767244722312 f v) :
    Agrees v [9,12,3,1,4,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,6,7,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 1-v 4-v 4 at h0
  have h1 := row real (⟨0,4,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,9,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨1,3,5,8,11⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 0 = v 0+v 2-v 3-v 5 at h3
  have h4 := row real (⟨4,7,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 5-v 4-v 6 = v 0+v 4-v 5-v 5 at h4
  have h5 := row real (⟨1,3,5,8,9⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 3 = v 0+v 2-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-9:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (3:ℝ)*h3 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (3:ℝ)*h3
  · change ((9:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (1:ℝ)*h1 + (6:ℝ)*h2 + (9:ℝ)*h3 + (-9:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (11500317127988853415787933816551276288364160130137572367891081740788808, [4,13,7,3,9,1,12]),
  (12780940922751131707309879054718843066255939018514350861848304135808072, [4,13,7,3,9,1,12]),
  (13979193166153472456190055765072200824366329619339819825928317573280840, [7,13,4,1,9,3,12]),
  (2335445360683729272087062554201699048818120738280254970470553569211464, [7,13,4,1,9,3,12]),
  (13865142044655617035734968023003362810604138825880505721758062782526536, [12,7,3,9,1,4,13]),
  (3674288784883966434056318754726241637585829978394713709965208699614280, [12,7,3,9,1,4,13]),
  (15758731159498251203398389515813853675748793621739885574145312393671752, [3,13,4,9,7,12,1]),
  (647079562774407912588447223336506501874689983837170577456332199264392, [7,12,4,3,1,13,9]),
  (8485969145587556742287563477907669365417253552938733299699290588938376, [7,12,4,3,1,13,9]),
  (3966930231075893032728483477737573950267562275301525679229767244722312, [9,12,3,1,4,7,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit291 f v real
  · exact orbit292 f v real
  · exact orbit293 f v real
  · exact orbit294 f v real
  · exact orbit295 f v real
  · exact orbit296 f v real
  · exact orbit297 f v real
  · exact orbit298 f v real
  · exact orbit299 f v real
  · exact orbit301 f v real

end Erdos132.ThirteenRigidSpectra22
#print axioms Erdos132.ThirteenRigidSpectra22.calibrated
