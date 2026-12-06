import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra11

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit161 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11382206532904082984188650103878215742039718304786879729560713545228864 f v) :
    Agrees v [3,9,12,4,7,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨5,8,9,10,5⟩ : Rhombus) (by decide)
  change v 8+v 6-v 6-v 6 = v 2+v 4-v 4-v 5 at h1
  have h2 := row real (⟨1,3,6,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h2
  have h3 := row real (⟨3,6,9,12,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 5 = v 1+v 3-v 4-v 4 at h3
  have h4 := row real (⟨1,3,6,12,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 5 = v 0+v 1-v 3-v 4 at h4
  have h5 := row real (⟨3,6,9,12,5⟩ : Rhombus) (by decide)
  change v 0+v 3-v 6-v 4 = v 1+v 3-v 4-v 4 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-3/4:ℝ)*h0 + (9/2:ℝ)*h1 + (3/4:ℝ)*h2 + (3/4:ℝ)*h3 + (15/4:ℝ)*h4 + (-9/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-9/4:ℝ)*h0 + (9/2:ℝ)*h1 + (9/4:ℝ)*h2 + (-3/4:ℝ)*h3 + (21/4:ℝ)*h4 + (-9/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (1/4:ℝ)*h0 + (3/2:ℝ)*h1 + (3/4:ℝ)*h2 + (-1/4:ℝ)*h3 + (7/4:ℝ)*h4 + (-3/2:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (3:ℝ)*h1 + (3/2:ℝ)*h2 + (1/2:ℝ)*h3 + (5/2:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4 + (-6:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (1/4:ℝ)*h0 + (-3/2:ℝ)*h1 + (3/4:ℝ)*h2 + (-1/4:ℝ)*h3 + (-5/4:ℝ)*h4 + (-3/2:ℝ)*h5

private theorem orbit162 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8358906790143104731545591706741249764748697655877624896480381101777472 f v) :
    Agrees v [3,9,12,4,7,1,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,7,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,3,6,12,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 3-v 1 = v 0+v 1-v 3-v 4 at h1
  have h2 := row real (⟨3,6,9,12,4⟩ : Rhombus) (by decide)
  change v 1+v 4-v 3-v 6 = v 1+v 3-v 4-v 4 at h2
  have h3 := row real (⟨1,3,6,12,2⟩ : Rhombus) (by decide)
  change v 1+v 2-v 4-v 6 = v 0+v 1-v 3-v 4 at h3
  have h4 := row real (⟨3,6,9,12,5⟩ : Rhombus) (by decide)
  change v 0+v 3-v 5-v 4 = v 1+v 3-v 4-v 4 at h4
  have h5 := row real (⟨0,5,6,7,8⟩ : Rhombus) (by decide)
  change v 4+v 5-v 0-v 5 = v 8+v 2-v 3-v 3 at h5
  simp only [zero] at h0 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-15/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (3/2:ℝ)*h3 + (9:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((12:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-3:ℝ)*h2 + (3:ℝ)*h3 + (9:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (6:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (5/2:ℝ)*h0 + (3/2:ℝ)*h1 + (1/2:ℝ)*h2 + (-1/2:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (12:ℝ)*h5

private theorem orbit163 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9283636085052163377680146240015803309339706611446585136307205722702912 f v) :
    Agrees v [13,3,7,1,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,7,10,7⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 6-v 4-v 4 at h0
  have h1 := row real (⟨1,4,5,7,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 4 at h1
  have h2 := row real (⟨2,9,4,11,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h2
  have h3 := row real (⟨6,9,10,12,6⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 3+v 2-v 4-v 2 at h3
  have h4 := row real (⟨1,4,5,7,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 0+v 2-v 0-v 4 at h4
  have h5 := row real (⟨3,8,7,12,10⟩ : Rhombus) (by decide)
  change v 2+v 2-v 4-v 5 = v 1+v 5-v 4-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (8:ℝ)*h1 + (-1:ℝ)*h2 + (-5:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-3:ℝ)*h1 + (2:ℝ)*h2 + (-3:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-6:ℝ)*h1 + (4:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (7/2:ℝ)*h0 + (-17/2:ℝ)*h1 + (7/2:ℝ)*h2 + (-2:ℝ)*h3 + (-11/2:ℝ)*h4 + (-13/2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4

private theorem orbit164 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 7882034795084688403276894617092276163837390710170267978369536751666240 f v) :
    Agrees v [13,3,7,1,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,5,7,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 4 at h0
  have h1 := row real (⟨2,9,4,11,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h1
  have h2 := row real (⟨1,4,5,7,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 0+v 2-v 0-v 4 at h2
  have h3 := row real (⟨1,4,5,7,3⟩ : Rhombus) (by decide)
  change v 4+v 2-v 2-v 3 = v 0+v 2-v 0-v 4 at h3
  have h4 := row real (⟨3,7,6,12,9⟩ : Rhombus) (by decide)
  change v 4+v 3-v 1-v 1 = v 1+v 4-v 3-v 2 at h4
  have h5 := row real (⟨1,4,5,7,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 5-v 1 = v 0+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (-3:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-7:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (12:ℝ)*h0 + (-1:ℝ)*h2 + (-6:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-4:ℝ)*h2 + (2:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (13:ℝ)*h1 + (4:ℝ)*h2 + (11:ℝ)*h3 + (-3:ℝ)*h4 + (-13:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (13:ℝ)*h1 + (1:ℝ)*h2 + (6:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit165 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18286890857442683510226142927702637686451988839571730073083702286582848 f v) :
    Agrees v [13,3,7,1,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,5,7,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 4 at h0
  have h1 := row real (⟨6,9,11,12,6⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 3+v 2-v 4-v 2 at h1
  have h2 := row real (⟨1,4,5,7,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 0+v 2-v 0-v 4 at h2
  have h3 := row real (⟨3,7,6,12,9⟩ : Rhombus) (by decide)
  change v 4+v 3-v 1-v 1 = v 1+v 4-v 3-v 2 at h3
  have h4 := row real (⟨3,8,7,12,11⟩ : Rhombus) (by decide)
  change v 2+v 2-v 4-v 5 = v 1+v 5-v 4-v 2 at h4
  have h5 := row real (⟨1,4,5,7,10⟩ : Rhombus) (by decide)
  change v 6+v 1-v 5-v 1 = v 0+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-5:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (-7:ℝ)*h2 + (2:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-6:ℝ)*h1 + (-1:ℝ)*h2 + (4:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((13:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (-9:ℝ)*h2 + (7/2:ℝ)*h3 + (-13/2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-7:ℝ)*h1 + (-12:ℝ)*h2 + (5/2:ℝ)*h3 + (-13/2:ℝ)*h4 + (13:ℝ)*h5

private theorem orbit167 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4870920036721670217401383501079192603791878642558408215470527858447424 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,3,6,12,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,6,11,12,10⟩ : Rhombus) (by decide)
  change v 5+v 1-v 2-v 3 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,11,3,9,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 1-v 3 = v 0+v 3-v 1-v 2 at h4
  have h5 := row real (⟨1,4,2,8,11⟩ : Rhombus) (by decide)
  change v 6+v 1-v 4-v 1 = v 0+v 2-v 0-v 5 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3 + (7:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (2:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-13:ℝ)*h1 + (18:ℝ)*h2 + (18:ℝ)*h3 + (9:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h2 + (8:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-13:ℝ)*h1 + (24:ℝ)*h2 + (11:ℝ)*h3 + (12:ℝ)*h4 + (13:ℝ)*h5

private theorem orbit170 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3576737284356555668677270280466194707916014759841056151730929364210752 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,3,6,12,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,6,11,12,10⟩ : Rhombus) (by decide)
  change v 6+v 2-v 2-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,4,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h4
  have h5 := row real (⟨3,10,5,7,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 1+v 6-v 1-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h3 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (7:ℝ)*h1 + (-13:ℝ)*h2 + (7:ℝ)*h3 + (-13:ℝ)*h4 + (7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (9:ℝ)*h3 + (9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (-13:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (12:ℝ)*h3 + (-1:ℝ)*h5

private theorem orbit173 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4331510478745105025758786796160251583454496791210002204696893868577856 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,3,6,12,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,6,11,12,10⟩ : Rhombus) (by decide)
  change v 6+v 2-v 0-v 2 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,4,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h4
  have h5 := row real (⟨3,7,5,10,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 4-v 1-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (7:ℝ)*h1 + (-13:ℝ)*h2 + (7:ℝ)*h3 + (-13:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (9:ℝ)*h3 + (-9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (-13:ℝ)*h2 + (4:ℝ)*h3 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (12:ℝ)*h3 + (1:ℝ)*h5

private theorem orbit174 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11502020375892031518495376156045663724663839332743435563725504212210752 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,10,8,11,8⟩ : Rhombus) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 6-v 5-v 5 at h2
  have h3 := row real (⟨0,3,6,12,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨1,4,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h4
  have h5 := row real (⟨1,4,2,8,10⟩ : Rhombus) (by decide)
  change v 3+v 0-v 2-v 5 = v 0+v 2-v 0-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h3 + (6:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h3 + (1:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (2:ℝ)*h3 + (2:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-13:ℝ)*h1 + (18:ℝ)*h3 + (18:ℝ)*h4 + (-9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h3 + (8:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-13:ℝ)*h2 + (-15:ℝ)*h3 + (24:ℝ)*h4 + (-12:ℝ)*h5

private theorem orbit177 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1202478250305416408291804421315719819004202559849700198770923478815808 f v) :
    Agrees v [13,3,7,1,9,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,12,6⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,7,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,3,6,12,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,4,2,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 2-v 0-v 5 at h3
  have h4 := row real (⟨2,4,9,11,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 2-v 2-v 6 at h4
  have h5 := row real (⟨3,7,5,10,3⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 1+v 4-v 1-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (7:ℝ)*h1 + (-13:ℝ)*h2 + (-13:ℝ)*h3 + (7:ℝ)*h4 + (-7:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (9:ℝ)*h4 + (-9:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (-13:ℝ)*h2 + (4:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (12:ℝ)*h4 + (1:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (11382206532904082984188650103878215742039718304786879729560713545228864, [3,9,12,4,7,13,1]),
  (8358906790143104731545591706741249764748697655877624896480381101777472, [3,9,12,4,7,1,13]),
  (9283636085052163377680146240015803309339706611446585136307205722702912, [13,3,7,1,4,9,12]),
  (7882034795084688403276894617092276163837390710170267978369536751666240, [13,3,7,1,4,9,12]),
  (18286890857442683510226142927702637686451988839571730073083702286582848, [13,3,7,1,4,9,12]),
  (4870920036721670217401383501079192603791878642558408215470527858447424, [13,3,7,1,9,4,12]),
  (3576737284356555668677270280466194707916014759841056151730929364210752, [13,3,7,1,9,4,12]),
  (4331510478745105025758786796160251583454496791210002204696893868577856, [13,3,7,1,9,4,12]),
  (11502020375892031518495376156045663724663839332743435563725504212210752, [13,3,7,1,9,4,12]),
  (1202478250305416408291804421315719819004202559849700198770923478815808, [13,3,7,1,9,4,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit161 f v real
  · exact orbit162 f v real
  · exact orbit163 f v real
  · exact orbit164 f v real
  · exact orbit165 f v real
  · exact orbit167 f v real
  · exact orbit170 f v real
  · exact orbit173 f v real
  · exact orbit174 f v real
  · exact orbit177 f v real

end Erdos132.ThirteenRigidSpectra11
#print axioms Erdos132.ThirteenRigidSpectra11.calibrated
