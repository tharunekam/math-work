import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra19

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit261 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17315149649153749230062711721544815371648300383290300665888864675340808 f v) :
    Agrees v [3,7,4,1,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,5,10,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,3,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,8,5,10,3⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 3 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,1,3,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,3,11⟩ : Rhombus) (by decide)
  change v 4+v 0-v 6-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨2,12,7,10,11⟩ : Rhombus) (by decide)
  change v 3+v 5-v 2-v 1 = v 1+v 3-v 3-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4

private theorem orbit262 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10414249091705662335367635633593488154829404665114475254426266923475464 f v) :
    Agrees v [3,7,4,1,13,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,5,10,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,3,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,8,5,10,3⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 3 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,1,3,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨1,7,4,11,6⟩ : Rhombus) (by decide)
  change v 1+v 0-v 3-v 4 = v 0+v 3-v 1-v 3 at h4
  have h5 := row real (⟨0,8,5,10,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 0-v 0 = v 8+v 2-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit263 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23617814102397964589989346133239021696894066344377947934085156413743624 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,8,12,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨3,8,9,12,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 0+v 4-v 2-v 4 at h1
  have h2 := row real (⟨3,8,9,12,4⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 3 = v 0+v 4-v 2-v 4 at h2
  have h3 := row real (⟨1,2,5,11,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 2-v 1 = v 0+v 1-v 2-v 3 at h3
  have h4 := row real (⟨2,5,6,11,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 5 = v 1+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,2,5,11,3⟩ : Rhombus) (by decide)
  change v 1+v 6-v 3-v 5 = v 0+v 1-v 2-v 3 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3/2:ℝ)*h0 + (9:ℝ)*h1 + (-9/2:ℝ)*h2 + (-3/2:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (12:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit264 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9607050362562290686773432287200541758105154954396983365340146663531016 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨5,7,8,11,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h0
  have h1 := row real (⟨1,2,5,12,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 2-v 1 = v 0+v 1-v 2-v 3 at h1
  have h2 := row real (⟨2,5,6,12,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 5 = v 1+v 2-v 3-v 3 at h2
  have h3 := row real (⟨1,2,5,12,3⟩ : Rhombus) (by decide)
  change v 1+v 6-v 3-v 5 = v 0+v 1-v 2-v 3 at h3
  have h4 := row real (⟨2,5,6,12,7⟩ : Rhombus) (by decide)
  change v 2+v 0-v 4-v 3 = v 1+v 2-v 3-v 3 at h4
  have h5 := row real (⟨1,2,5,12,1⟩ : Rhombus) (by decide)
  change v 8+v 0-v 4-v 4 = v 0+v 1-v 2-v 3 at h5
  simp only [zero] at h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h2 + (-9:ℝ)*h4 + (6:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (-6:ℝ)*h4 + (4:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (1:ℝ)*h1 + (5:ℝ)*h2 + (-12:ℝ)*h4 + (10:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (6:ℝ)*h2 + (3:ℝ)*h3 + (-9:ℝ)*h4 + (9:ℝ)*h5

private theorem orbit265 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9618400427699273768892436984073764922708295629314797554013531922080264 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨3,9,8,10,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 0+v 2-v 4-v 3 at h0
  have h1 := row real (⟨5,10,7,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 2+v 3-v 3-v 4 at h1
  have h2 := row real (⟨5,7,8,12,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h2
  have h3 := row real (⟨1,4,6,8,12⟩ : Rhombus) (by decide)
  change v 3+v 3-v 4-v 1 = v 0+v 1-v 3-v 4 at h3
  have h4 := row real (⟨3,9,8,10,7⟩ : Rhombus) (by decide)
  change v 2+v 4-v 0-v 0 = v 0+v 2-v 4-v 3 at h4
  have h5 := row real (⟨2,6,5,12,3⟩ : Rhombus) (by decide)
  change v 6+v 3-v 3-v 5 = v 1+v 3-v 2-v 5 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-3/2:ℝ)*h3 + (3/2:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-5:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-3:ℝ)*h1 + (-3/2:ℝ)*h3 + (3/2:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit266 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23640095251898813117540342336873940840779598316241612005909114502619656 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨3,9,8,10,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 0+v 2-v 4-v 3 at h0
  have h1 := row real (⟨5,10,7,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 2+v 3-v 3-v 4 at h1
  have h2 := row real (⟨5,7,8,12,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h2
  have h3 := row real (⟨1,4,6,8,12⟩ : Rhombus) (by decide)
  change v 3+v 3-v 4-v 1 = v 0+v 1-v 3-v 4 at h3
  have h4 := row real (⟨3,9,8,10,7⟩ : Rhombus) (by decide)
  change v 2+v 4-v 0-v 0 = v 0+v 2-v 4-v 3 at h4
  have h5 := row real (⟨2,6,5,12,3⟩ : Rhombus) (by decide)
  change v 6+v 3-v 3-v 5 = v 1+v 3-v 2-v 5 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-3/2:ℝ)*h3 + (3/2:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-5:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-3:ℝ)*h1 + (-3/2:ℝ)*h3 + (3/2:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit267 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23617785926299458161308824091719451065266802373438042194340714562822664 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,7,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,2,1,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,3,7,12,8⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 2 = v 8+v 0-v 4-v 4 at h3
  have h4 := row real (⟨0,8,1,3,5⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨4,6,9,10,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 3 = v 1+v 3-v 2-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3 + (-9:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2

private theorem orbit268 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9607038638697228152664425740285229905162123458875347672187428305740296 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,3,5⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,3,6⟩ : Rhombus) (by decide)
  change v 3+v 4-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,11,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h4
  have h5 := row real (⟨3,8,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 0-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

private theorem orbit269 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8097597562061142956569725696636169892335218286284638108618554942267912 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,3,5⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,3,6⟩ : Rhombus) (by decide)
  change v 3+v 4-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,11,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h4
  have h5 := row real (⟨3,8,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 0-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

private theorem orbit270 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9618412360422247401635386711720463671888562724842558750804476941148680 f v) :
    Agrees v [3,9,4,7,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 6-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,3,5⟩ : Rhombus) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,3,6⟩ : Rhombus) (by decide)
  change v 3+v 4-v 3-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,12,2⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 4 = v 2+v 3-v 4-v 5 at h4
  have h5 := row real (⟨3,8,7,9,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 0+v 0-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

def profiles : List (ℕ × List ℕ) := [
  (17315149649153749230062711721544815371648300383290300665888864675340808, [3,7,4,1,9,13,12]),
  (10414249091705662335367635633593488154829404665114475254426266923475464, [3,7,4,1,13,9,12]),
  (23617814102397964589989346133239021696894066344377947934085156413743624, [3,9,4,7,1,13,12]),
  (9607050362562290686773432287200541758105154954396983365340146663531016, [3,9,4,7,1,13,12]),
  (9618400427699273768892436984073764922708295629314797554013531922080264, [3,9,4,7,1,13,12]),
  (23640095251898813117540342336873940840779598316241612005909114502619656, [3,9,4,7,1,13,12]),
  (23617785926299458161308824091719451065266802373438042194340714562822664, [3,9,4,7,1,13,12]),
  (9607038638697228152664425740285229905162123458875347672187428305740296, [3,9,4,7,1,13,12]),
  (8097597562061142956569725696636169892335218286284638108618554942267912, [3,9,4,7,1,13,12]),
  (9618412360422247401635386711720463671888562724842558750804476941148680, [3,9,4,7,1,13,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit261 f v real
  · exact orbit262 f v real
  · exact orbit263 f v real
  · exact orbit264 f v real
  · exact orbit265 f v real
  · exact orbit266 f v real
  · exact orbit267 f v real
  · exact orbit268 f v real
  · exact orbit269 f v real
  · exact orbit270 f v real

end Erdos132.ThirteenRigidSpectra19
#print axioms Erdos132.ThirteenRigidSpectra19.calibrated
