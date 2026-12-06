import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra09

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit127 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7148050880459280169484323872894591318557279050501602279939505807761984 f v) :
    Agrees v [9,13,1,3,7,12,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,7,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 5 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,7,5,6,12⟩ : Rhombus) (by decide)
  change v 3+v 3-v 6-v 2 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨3,7,4,11,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 3-v 1-v 4 at h4
  have h5 := row real (⟨3,9,8,10,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h2 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3 + (9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 6=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3

private theorem orbit128 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3710631352325048773729489495931415501921738725854769633877218005164608 f v) :
    Agrees v [9,13,1,3,7,12,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,7,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,2,7,12,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 5 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,7,5,6,12⟩ : Rhombus) (by decide)
  change v 3+v 3-v 2-v 6 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨3,7,4,11,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 3-v 1-v 4 at h4
  have h5 := row real (⟨3,9,8,10,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 1+v 4-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h2 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3 + (9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 6=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3

private theorem orbit133 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1161348225180382542367282961877353301938925709297910977568133322973760 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,7,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 6 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,7,5,6,12⟩ : Rhombus) (by decide)
  change v 3+v 3-v 5-v 2 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨3,9,8,11,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 1+v 4-v 4-v 6 at h4
  have h5 := row real (⟨6,8,7,10,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 2+v 4-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h2 + (-9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3 + (-9:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2

private theorem orbit134 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14095369481137391749927350021373724223103701074585150378771234346050112 f v) :
    Agrees v [9,13,1,3,7,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨1,2,7,11,1⟩ : Rhombus) (by decide)
  change v 8+v 0-v 3-v 3 = v 0+v 0-v 3-v 6 at h1
  have h2 := row real (⟨3,9,8,11,8⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 1+v 4-v 4-v 6 at h2
  have h3 := row real (⟨3,12,4,7,4⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 1+v 4-v 1-v 3 at h3
  have h4 := row real (⟨5,9,10,12,5⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 4-v 5-v 4 at h4
  have h5 := row real (⟨3,5,9,10,1⟩ : Rhombus) (by decide)
  change v 2+v 4-v 5-v 2 = v 1+v 2-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((9:ℕ):ℝ)*v 0=((9:ℕ):ℝ)*v 0
    rfl
  · change ((9:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (13:ℝ)*h1 + (-13:ℝ)*h2 + (8:ℝ)*h3 + (-8:ℝ)*h4 + (4:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 2=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (-2:ℝ)*h4 + (1:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (-6:ℝ)*h4 + (3:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (7:ℝ)*h1 + (-7:ℝ)*h2 + (5:ℝ)*h3 + (-5:ℝ)*h4 + (7:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (-4:ℝ)*h2 + (8:ℝ)*h3 + (1:ℝ)*h4 + (4:ℝ)*h5
  · change ((9:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (12:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (-6:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit136 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22560230900952755246622851388405476789839008325102132738196462541546048 f v) :
    Agrees v [13,4,9,3,7,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,10,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,5,7,11,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨1,9,8,10,8⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 0+v 4-v 4-v 5 at h3
  have h4 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 1+v 4-v 3-v 4 at h4
  have h5 := row real (⟨4,7,9,12,4⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 1+v 3-v 4-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (4:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3 + (-9:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (2:ℝ)*h1 + (5:ℝ)*h2 + (7:ℝ)*h3 + (-7:ℝ)*h4 + (13:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (12:ℝ)*h3 + (-12:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h3 + (12:ℝ)*h4

private theorem orbit138 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18839441883602449427760299721519862945494090806443147367753815492993600 f v) :
    Agrees v [13,4,9,3,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,5,7,11,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 6 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨1,10,2,7,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 0-v 3 at h2
  have h3 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 1+v 4-v 3-v 4 at h3
  have h4 := row real (⟨1,10,2,7,6⟩ : Rhombus) (by decide)
  change v 5+v 0-v 4-v 3 = v 0+v 4-v 0-v 3 at h4
  have h5 := row real (⟨3,9,7,8,3⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 1+v 4-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h2 + (-2:ℝ)*h3 + (-4:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (18:ℝ)*h2 + (15:ℝ)*h3 + (-9:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h2 + (5:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (3:ℝ)*h3 + (-7:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (6:ℝ)*h3 + (-1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (-13:ℝ)*h1 + (24:ℝ)*h2 + (20:ℝ)*h3 + (-12:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit139 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18990270476830737477016176355310101190356569454362721349235178803634752 f v) :
    Agrees v [13,4,9,3,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,6,7,11,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 6 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨1,10,2,7,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 0-v 3 at h2
  have h3 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 1+v 4-v 3-v 4 at h3
  have h4 := row real (⟨1,10,2,7,6⟩ : Rhombus) (by decide)
  change v 5+v 0-v 4-v 3 = v 0+v 4-v 0-v 3 at h4
  have h5 := row real (⟨3,9,7,8,3⟩ : Rhombus) (by decide)
  change v 8+v 3-v 5-v 5 = v 1+v 4-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h2 + (-2:ℝ)*h3 + (-4:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (18:ℝ)*h2 + (15:ℝ)*h3 + (-9:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h2 + (5:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (3:ℝ)*h3 + (-7:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h2 + (6:ℝ)*h3 + (-1:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-13:ℝ)*h0 + (-13:ℝ)*h1 + (24:ℝ)*h2 + (20:ℝ)*h3 + (-12:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit142 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9717755230847570091172464336842490070280881541021069770216237668573760 f v) :
    Agrees v [13,4,9,3,7,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,11,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,5,7,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨1,9,8,11,8⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 0+v 4-v 4-v 5 at h3
  have h4 := row real (⟨1,10,2,7,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 0-v 3 at h4
  have h5 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 1+v 4-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (4:ℝ)*h3 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3 + (-9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (2:ℝ)*h1 + (5:ℝ)*h2 + (7:ℝ)*h3 + (-13:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (12:ℝ)*h3 + (-12:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit143 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7149780818691899783104477078271139389063280725321250932024581953495616 f v) :
    Agrees v [13,4,9,3,7,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,11,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,6,7,12,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨1,9,8,11,8⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 0+v 4-v 4-v 5 at h3
  have h4 := row real (⟨1,10,2,7,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 0-v 3 at h4
  have h5 := row real (⟨3,9,7,8,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 1+v 4-v 3-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (4:ℝ)*h3 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3 + (-9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (2:ℝ)*h1 + (5:ℝ)*h2 + (7:ℝ)*h3 + (-13:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (12:ℝ)*h3 + (-12:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit146 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3459051631264395429003402675841954468757450540734443925861870810767936 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,7,11,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,8,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,4,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,9,2,12,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 5-v 0-v 2 at h3
  have h4 := row real (⟨3,8,4,10,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 4-v 1-v 6 at h4
  have h5 := row real (⟨1,9,2,12,10⟩ : Rhombus) (by decide)
  change v 2+v 5-v 3-v 0 = v 0+v 5-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (2:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-13:ℝ)*h1 + (18:ℝ)*h2 + (-18:ℝ)*h3 + (9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h2 + (-8:ℝ)*h3 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-13:ℝ)*h1 + (24:ℝ)*h2 + (-24:ℝ)*h3 + (13:ℝ)*h4 + (12:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (7148050880459280169484323872894591318557279050501602279939505807761984, [9,13,1,3,7,12,4]),
  (3710631352325048773729489495931415501921738725854769633877218005164608, [9,13,1,3,7,12,4]),
  (1161348225180382542367282961877353301938925709297910977568133322973760, [9,13,1,3,7,4,12]),
  (14095369481137391749927350021373724223103701074585150378771234346050112, [9,13,1,3,7,4,12]),
  (22560230900952755246622851388405476789839008325102132738196462541546048, [13,4,9,3,7,12,1]),
  (18839441883602449427760299721519862945494090806443147367753815492993600, [13,4,9,3,7,1,12]),
  (18990270476830737477016176355310101190356569454362721349235178803634752, [13,4,9,3,7,1,12]),
  (9717755230847570091172464336842490070280881541021069770216237668573760, [13,4,9,3,7,12,1]),
  (7149780818691899783104477078271139389063280725321250932024581953495616, [13,4,9,3,7,12,1]),
  (3459051631264395429003402675841954468757450540734443925861870810767936, [13,3,7,1,9,4,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit127 f v real
  · exact orbit128 f v real
  · exact orbit133 f v real
  · exact orbit134 f v real
  · exact orbit136 f v real
  · exact orbit138 f v real
  · exact orbit139 f v real
  · exact orbit142 f v real
  · exact orbit143 f v real
  · exact orbit146 f v real

end Erdos132.ThirteenRigidSpectra09
#print axioms Erdos132.ThirteenRigidSpectra09.calibrated
