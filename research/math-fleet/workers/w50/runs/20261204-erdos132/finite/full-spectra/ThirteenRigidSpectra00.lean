import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra00

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit001 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17882566912596679487775711246037127186043557259852022155627330755629568 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,7,12,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨5,12,8,10,2⟩ : Rhombus) (by decide)
  change v 5+v 4-v 5-v 6 = v 1+v 0-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit002 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7368187714014818972210489899104120824481484073182792347498426860048896 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,7,12,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨5,6,10,11,2⟩ : Rhombus) (by decide)
  change v 5+v 3-v 6-v 2 = v 1+v 0-v 2-v 1 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit004 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19930997326031057245064620247419481552493264295101552732390044733542912 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,7,12,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨2,11,9,10,6⟩ : Rhombus) (by decide)
  change v 3+v 5-v 2-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit005 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9794057380789305686624737111704750020362111130347890938996591381451264 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,7,12,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨4,9,5,10,6⟩ : Rhombus) (by decide)
  change v 5+v 2-v 1-v 6 = v 1+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-9:ℝ)*h2 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit007 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 169868783170801392382940968071766430877593277034589753938098534748672 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,7,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 5-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit008 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5861800694138435077833839180842412624567466174187657657721537244959232 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,7,12,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 5-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit009 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10579778190426076694163489804334952760324918496170522616992051736089088 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,7,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 5-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit010 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1521236123118573757994689031133553663234143075169637939353271505261056 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,7,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 5-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit011 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23004122508293675050395787614337797215026962500015038301294150155244032 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,7,12,5⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 5-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit013 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18663557937273813730556637464628938253693639400997018582925884415545856 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,7,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,10,3⟩ : Rhombus) (by decide)
  change v 4+v 5-v 5-v 6 = v 0+v 1-v 1-v 2 at h5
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
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (17882566912596679487775711246037127186043557259852022155627330755629568, [3,1,4,9,12,7,13]),
  (7368187714014818972210489899104120824481484073182792347498426860048896, [3,1,4,9,12,7,13]),
  (19930997326031057245064620247419481552493264295101552732390044733542912, [3,1,4,9,12,7,13]),
  (9794057380789305686624737111704750020362111130347890938996591381451264, [3,1,4,9,12,7,13]),
  (169868783170801392382940968071766430877593277034589753938098534748672, [3,1,4,9,12,7,13]),
  (5861800694138435077833839180842412624567466174187657657721537244959232, [3,1,4,9,12,7,13]),
  (10579778190426076694163489804334952760324918496170522616992051736089088, [3,1,4,9,12,7,13]),
  (1521236123118573757994689031133553663234143075169637939353271505261056, [3,1,4,9,12,7,13]),
  (23004122508293675050395787614337797215026962500015038301294150155244032, [3,1,4,9,12,7,13]),
  (18663557937273813730556637464628938253693639400997018582925884415545856, [3,1,4,9,12,7,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit001 f v real
  · exact orbit002 f v real
  · exact orbit004 f v real
  · exact orbit005 f v real
  · exact orbit007 f v real
  · exact orbit008 f v real
  · exact orbit009 f v real
  · exact orbit010 f v real
  · exact orbit011 f v real
  · exact orbit013 f v real

end Erdos132.ThirteenRigidSpectra00
#print axioms Erdos132.ThirteenRigidSpectra00.calibrated
