import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra23

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit303 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19702505103220201759258732243037493268996415014079655448722832486040200 f v) :
    Agrees v [4,1,3,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,5,6,5⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,8,2,10,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 2 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,5,6,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,2,10,3⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,8,2,10,9⟩ : Rhombus) (by decide)
  change v 3+v 5-v 3-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,11,3,9,5⟩ : Rhombus) (by decide)
  change v 0+v 6-v 3-v 4 = v 0+v 3-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit304 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17266558168230020675308156053105304965485592652692995467178612907311752 f v) :
    Agrees v [4,1,3,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,5,6,5⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,8,2,11,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 2 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,5,6,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,2,11,3⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,8,2,11,9⟩ : Rhombus) (by decide)
  change v 3+v 5-v 3-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,12,3,9,5⟩ : Rhombus) (by decide)
  change v 0+v 6-v 3-v 4 = v 0+v 3-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit305 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17280314168375182067984649442371166794289402997642961144456689826398856 f v) :
    Agrees v [4,1,3,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,5,6,5⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,8,2,11,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 2 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,5,6,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,2,11,3⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,8,2,11,9⟩ : Rhombus) (by decide)
  change v 3+v 5-v 3-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨2,3,4,7,10⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 3 = v 1+v 2-v 1-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-4:ℝ)*h2 + (5:ℝ)*h3 + (4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit306 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15389422712189474737922109087605656071921146077813934308111359369032328 f v) :
    Agrees v [3,13,4,7,9,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,6,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨1,11,5,10,1⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 0+v 3-v 3-v 2 at h1
  have h2 := row real (⟨3,6,7,12,3⟩ : Rhombus) (by decide)
  change v 8+v 5-v 5-v 5 = v 2+v 0-v 3-v 5 at h2
  have h3 := row real (⟨1,8,4,12,5⟩ : Rhombus) (by decide)
  change v 5+v 0-v 5-v 3 = v 0+v 3-v 1-v 5 at h3
  have h4 := row real (⟨1,11,5,10,5⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 0 = v 0+v 3-v 3-v 2 at h4
  have h5 := row real (⟨1,11,5,10,7⟩ : Rhombus) (by decide)
  change v 3+v 6-v 3-v 1 = v 0+v 3-v 3-v 2 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit307 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8270309361361265312772342094981653204170397769689372359529888465629832 f v) :
    Agrees v [4,13,3,7,9,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,6,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,10,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,5,4,8,4⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 1+v 3-v 1-v 0 at h2
  have h3 := row real (⟨3,7,6,10,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 2+v 4-v 2-v 5 at h3
  have h4 := row real (⟨5,8,6,9,6⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 3+v 0-v 2-v 3 at h4
  have h5 := row real (⟨2,5,4,8,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 3-v 0 = v 1+v 3-v 1-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-8:ℝ)*h2 + (-3:ℝ)*h3 + (-4:ℝ)*h4 + (4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1
  · change ((4:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (4:ℝ)*h4

private theorem orbit308 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7873207562740366573665310099651248990721107639491713948888182930125448 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,4,1,7,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,7,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 2-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨3,8,9,10,3⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h3
  have h4 := row real (⟨5,9,7,8,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 3+v 4-v 0-v 4 at h4
  have h5 := row real (⟨5,9,7,8,4⟩ : Rhombus) (by decide)
  change v 4+v 6-v 0-v 3 = v 3+v 4-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h4

private theorem orbit309 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23091897628054016131318676733096026371028572177687761074399078363784 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,2,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,7,11,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,2,3,9,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 0-v 2 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨3,7,6,11,2⟩ : Rhombus) (by decide)
  change v 2+v 3-v 4-v 5 = v 2+v 4-v 3-v 4 at h4
  have h5 := row real (⟨4,5,8,12,2⟩ : Rhombus) (by decide)
  change v 1+v 5-v 3-v 6 = v 1+v 3-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (-12:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (16:ℝ)*h0 + (-3:ℝ)*h1 + (-12:ℝ)*h2 + (-3:ℝ)*h3 + (-36:ℝ)*h4 + (-12:ℝ)*h5

private theorem orbit310 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23136932318164058992432478342689156270415930045300385233848333611656 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,5,6,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,2,3,9,3⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,9,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 0-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨3,6,7,12,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 2+v 3-v 4-v 5 at h3
  have h4 := row real (⟨3,9,6,7,3⟩ : Rhombus) (by decide)
  change v 8+v 2-v 4-v 4 = v 2+v 2-v 3-v 4 at h4
  have h5 := row real (⟨4,8,5,11,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 5-v 5 = v 1+v 5-v 3-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (9:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-12:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (12:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (9:ℝ)*h1 + (9:ℝ)*h2 + (36:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit311 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11846818806321901852758580493924338262423229122484655087991653259424392 f v) :
    Agrees v [4,9,3,12,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,12,6⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,5,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨3,6,8,12,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 2+v 4-v 0-v 4 at h2
  have h3 := row real (⟨5,9,7,10,5⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 3+v 5-v 5-v 6 at h3
  have h4 := row real (⟨3,6,8,12,2⟩ : Rhombus) (by decide)
  change v 2+v 0-v 4-v 5 = v 2+v 4-v 0-v 4 at h4
  have h5 := row real (⟨1,4,7,11,8⟩ : Rhombus) (by decide)
  change v 0+v 5-v 2-v 1 = v 0+v 1-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (-6:ℝ)*h4 + (-2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h2
  · change ((4:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1
  · change ((4:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h2
  · change ((4:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h2 + (-4:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-1:ℝ)*h2 + (4:ℝ)*h3

private theorem orbit312 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11823051769721065793538560304467589019318053384952787901407827596817032 f v) :
    Agrees v [4,9,3,12,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨1,6,9,11,1⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 0+v 4-v 5-v 4 at h1
  have h2 := row real (⟨1,12,6,9,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 0+v 5-v 4-v 5 at h2
  have h3 := row real (⟨5,7,9,10,5⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 3+v 5-v 5-v 6 at h3
  have h4 := row real (⟨1,6,9,11,2⟩ : Rhombus) (by decide)
  change v 5+v 0-v 4-v 6 = v 0+v 4-v 5-v 4 at h4
  have h5 := row real (⟨2,3,8,12,1⟩ : Rhombus) (by decide)
  change v 5+v 5-v 0-v 1 = v 1+v 2-v 0-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4 + (-2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 3=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-1:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (19702505103220201759258732243037493268996415014079655448722832486040200, [4,1,3,7,9,12,13]),
  (17266558168230020675308156053105304965485592652692995467178612907311752, [4,1,3,7,9,12,13]),
  (17280314168375182067984649442371166794289402997642961144456689826398856, [4,1,3,7,9,12,13]),
  (15389422712189474737922109087605656071921146077813934308111359369032328, [3,13,4,7,9,1,12]),
  (8270309361361265312772342094981653204170397769689372359529888465629832, [4,13,3,7,9,12,1]),
  (7873207562740366573665310099651248990721107639491713948888182930125448, [3,9,12,4,7,13,1]),
  (23091897628054016131318676733096026371028572177687761074399078363784, [12,9,3,4,1,7,13]),
  (23136932318164058992432478342689156270415930045300385233848333611656, [12,9,3,4,1,7,13]),
  (11846818806321901852758580493924338262423229122484655087991653259424392, [4,9,3,12,1,7,13]),
  (11823051769721065793538560304467589019318053384952787901407827596817032, [4,9,3,12,1,7,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit303 f v real
  · exact orbit304 f v real
  · exact orbit305 f v real
  · exact orbit306 f v real
  · exact orbit307 f v real
  · exact orbit308 f v real
  · exact orbit309 f v real
  · exact orbit310 f v real
  · exact orbit311 f v real
  · exact orbit312 f v real

end Erdos132.ThirteenRigidSpectra23
#print axioms Erdos132.ThirteenRigidSpectra23.calibrated
