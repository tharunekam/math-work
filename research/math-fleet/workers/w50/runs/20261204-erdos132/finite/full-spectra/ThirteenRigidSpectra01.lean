import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra01

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit014 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 6292739208911245804290818487941694164316251701534033183581544957088256 f v) :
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
  have h5 := row real (⟨5,12,8,11,2⟩ : Rhombus) (by decide)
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

private theorem orbit015 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10579357558524477183905796870041920209295509712756248983154401684230656 f v) :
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
  have h5 := row real (⟨2,9,10,12,1⟩ : Rhombus) (by decide)
  change v 3+v 5-v 6-v 2 = v 0+v 1-v 2-v 1 at h5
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

private theorem orbit016 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 226738051193743537592979372663578839870151359473416826422648161440256 f v) :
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
  have h5 := row real (⟨3,9,10,12,1⟩ : Rhombus) (by decide)
  change v 4+v 5-v 6-v 5 = v 0+v 1-v 2-v 1 at h5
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

private theorem orbit017 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23435061023066485776852766921437078754775748027361413827154157867373056 f v) :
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
  have h5 := row real (⟨4,9,5,11,6⟩ : Rhombus) (by decide)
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

private theorem orbit019 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17369059865348983510154927806158963430329647685300797469995261071725056 f v) :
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
  have h5 := row real (⟨3,9,10,12,1⟩ : Rhombus) (by decide)
  change v 4+v 5-v 6-v 5 = v 0+v 1-v 2-v 1 at h5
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

private theorem orbit020 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 226738036330020247438631988128639857709043987555593020946238658318848 f v) :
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
  have h5 := row real (⟨1,4,8,11,3⟩ : Rhombus) (by decide)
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

private theorem orbit021 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10579357569370977963430082077581374845637012550783920529702057806926336 f v) :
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
  have h5 := row real (⟨1,4,8,11,3⟩ : Rhombus) (by decide)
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

private theorem orbit022 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15782627279344927532318797075678015050362444056193885528857628135920128 f v) :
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
  have h5 := row real (⟨1,4,8,11,3⟩ : Rhombus) (by decide)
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

private theorem orbit023 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7984528509985007776684511435823557272565126247234813019025522718413312 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,12,10,11,10⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 4 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨1,4,8,11,3⟩ : Rhombus) (by decide)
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
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h2 + (-9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit025 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 550152510334232672115496118655874900859932642946455837044717121442304 f v) :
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
  have h5 := row real (⟨3,12,9,10,1⟩ : Rhombus) (by decide)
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
  (6292739208911245804290818487941694164316251701534033183581544957088256, [3,1,4,9,12,7,13]),
  (10579357558524477183905796870041920209295509712756248983154401684230656, [3,1,4,9,12,7,13]),
  (226738051193743537592979372663578839870151359473416826422648161440256, [3,1,4,9,12,7,13]),
  (23435061023066485776852766921437078754775748027361413827154157867373056, [3,1,4,9,12,7,13]),
  (17369059865348983510154927806158963430329647685300797469995261071725056, [3,1,4,9,12,7,13]),
  (226738036330020247438631988128639857709043987555593020946238658318848, [3,1,4,9,12,7,13]),
  (10579357569370977963430082077581374845637012550783920529702057806926336, [3,1,4,9,12,7,13]),
  (15782627279344927532318797075678015050362444056193885528857628135920128, [3,1,4,9,12,7,13]),
  (7984528509985007776684511435823557272565126247234813019025522718413312, [3,1,4,9,12,7,13]),
  (550152510334232672115496118655874900859932642946455837044717121442304, [3,1,4,9,12,7,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit014 f v real
  · exact orbit015 f v real
  · exact orbit016 f v real
  · exact orbit017 f v real
  · exact orbit019 f v real
  · exact orbit020 f v real
  · exact orbit021 f v real
  · exact orbit022 f v real
  · exact orbit023 f v real
  · exact orbit025 f v real

end Erdos132.ThirteenRigidSpectra01
#print axioms Erdos132.ThirteenRigidSpectra01.calibrated
