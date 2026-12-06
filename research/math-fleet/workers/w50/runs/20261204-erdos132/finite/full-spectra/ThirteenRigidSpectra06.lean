import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra06

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit088 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16500681048766597210996631199083156038017497343608611691249173617246784 f v) :
    Agrees v [3,9,7,4,12,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 5-v 5-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨4,8,7,11,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 6 = v 1+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-9:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit089 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13063263182256718280898116943430963978027855942694354759706844626223680 f v) :
    Agrees v [3,9,7,4,12,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 6-v 6-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨6,12,7,10,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 2+v 5-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3

private theorem orbit090 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13053171287489924364630259330803781718144891919046477357145176429625920 f v) :
    Agrees v [3,9,7,4,12,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 5-v 5-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,9,6,11,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 6 = v 1+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-9:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit091 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16518340620599400358254042082079414178109170762130865121733265026777664 f v) :
    Agrees v [3,9,7,4,12,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 6-v 6-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨6,12,7,10,7⟩ : Rhombus) (by decide)
  change v 6+v 6-v 8-v 6 = v 2+v 5-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3

private theorem orbit092 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13266321720322539049265130101774235517689521320086839815371999012258368 f v) :
    Agrees v [3,9,7,4,12,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 5-v 5-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,5,6,9,11⟩ : Rhombus) (by decide)
  change v 6+v 3-v 1-v 2 = v 1+v 0-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h5

private theorem orbit093 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16299289405159377081511186011712888332930540020327692917023754854924864 f v) :
    Agrees v [3,9,7,4,12,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 5-v 5-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨6,12,7,10,7⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 2+v 6-v 2-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit094 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 13278093675242394696795008719269409432766724324473935952713078545121856 f v) :
    Agrees v [3,9,7,4,12,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,10,8,9,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,3,2,5,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,2,6⟩ : Rhombus) (by decide)
  change v 2+v 6-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,5,1,2,8⟩ : Rhombus) (by decide)
  change v 3+v 6-v 6-v 2 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨6,10,7,11,6⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (3:ℝ)*h3

private theorem orbit095 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19696159795507171971728973373284345814635861247917369658914710468239936 f v) :
    Agrees v [1,7,4,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,8,9,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,8,9,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,7,2,10,4⟩ : Rhombus) (by decide)
  change v 1+v 5-v 1-v 6 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,7,2,10,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,7,6,9,10⟩ : Rhombus) (by decide)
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

private theorem orbit096 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18240323935628826915226867071735476985064616325775617368987552287105600 f v) :
    Agrees v [1,7,4,9,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,8,9,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,8,9,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 2-v 0 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,9,1,2,5⟩ : Rhombus) (by decide)
  change v 2+v 4-v 0-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨3,7,6,9,10⟩ : Rhombus) (by decide)
  change v 0+v 6-v 1-v 2 = v 1+v 0-v 2-v 0 at h3
  have h4 := row real (⟨9,10,11,12,1⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 4 = v 0+v 3-v 1-v 1 at h4
  have h5 := row real (⟨3,5,4,9,6⟩ : Rhombus) (by decide)
  change v 4+v 5-v 3-v 4 = v 1+v 2-v 1-v 0 at h5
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
  · change ((1:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-5/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-1/2:ℝ)*h4
  · change ((1:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7/2:ℝ)*h0 + (-5/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (-1/2:ℝ)*h4 + (1:ℝ)*h5
  · change ((1:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3

private theorem orbit097 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18240378811852363306539842908127552550006158631596320944582940535366208 f v) :
    Agrees v [1,7,4,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,8,9,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,8,9,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,7,2,11,4⟩ : Rhombus) (by decide)
  change v 1+v 5-v 1-v 6 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,7,2,11,6⟩ : Rhombus) (by decide)
  change v 2+v 3-v 0-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,7,6,9,11⟩ : Rhombus) (by decide)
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

def profiles : List (ℕ × List ℕ) := [
  (16500681048766597210996631199083156038017497343608611691249173617246784, [3,9,7,4,12,1,13]),
  (13063263182256718280898116943430963978027855942694354759706844626223680, [3,9,7,4,12,13,1]),
  (13053171287489924364630259330803781718144891919046477357145176429625920, [3,9,7,4,12,1,13]),
  (16518340620599400358254042082079414178109170762130865121733265026777664, [3,9,7,4,12,13,1]),
  (13266321720322539049265130101774235517689521320086839815371999012258368, [3,9,7,4,12,1,13]),
  (16299289405159377081511186011712888332930540020327692917023754854924864, [3,9,7,4,12,1,13]),
  (13278093675242394696795008719269409432766724324473935952713078545121856, [3,9,7,4,12,13,1]),
  (19696159795507171971728973373284345814635861247917369658914710468239936, [1,7,4,3,9,12,13]),
  (18240323935628826915226867071735476985064616325775617368987552287105600, [1,7,4,9,3,12,13]),
  (18240378811852363306539842908127552550006158631596320944582940535366208, [1,7,4,3,9,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit088 f v real
  · exact orbit089 f v real
  · exact orbit090 f v real
  · exact orbit091 f v real
  · exact orbit092 f v real
  · exact orbit093 f v real
  · exact orbit094 f v real
  · exact orbit095 f v real
  · exact orbit096 f v real
  · exact orbit097 f v real

end Erdos132.ThirteenRigidSpectra06
#print axioms Erdos132.ThirteenRigidSpectra06.calibrated
