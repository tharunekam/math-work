import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra08

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit115 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2772734670450991494402563347593768689591737656480536075718016474358336 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,11,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 5 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,5,6,11,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 5-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨5,7,8,9,11⟩ : Rhombus) (by decide)
  change v 2+v 6-v 4-v 3 = v 2+v 3-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-4:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit116 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23638889244577224810622950597992056226992804925557183553884331753415232 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 5-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,9,4,11,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 0-v 1-v 3 at h4
  have h5 := row real (⟨5,7,8,9,5⟩ : Rhombus) (by decide)
  change v 8+v 0-v 1-v 1 = v 2+v 3-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (-5:ℝ)*h2 + (-3:ℝ)*h4 + (-1:ℝ)*h5

private theorem orbit117 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10677842212129143848350157019573196750703225508615934073895527367123520 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,12,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨0,9,1,2,3⟩ : Rhombus) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 5-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,9,4,11,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 0-v 1-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit118 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1748480276465613207836427697078106386918353871344317238223732548117056 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,11,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,5,6,11,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,10,4,9,1⟩ : Rhombus) (by decide)
  change v 1+v 5-v 3-v 0 = v 1+v 3-v 1-v 0 at h4
  have h5 := row real (⟨5,7,8,9,5⟩ : Rhombus) (by decide)
  change v 8+v 0-v 1-v 1 = v 2+v 3-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit119 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12532445782503188565232405867080247640680963056109321529950843410653760 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,11,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,5,6,11,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,10,4,9,1⟩ : Rhombus) (by decide)
  change v 1+v 5-v 3-v 0 = v 1+v 3-v 1-v 0 at h4
  have h5 := row real (⟨5,7,8,9,5⟩ : Rhombus) (by decide)
  change v 8+v 0-v 1-v 1 = v 2+v 3-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4 + (-1:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h3 + (-3:ℝ)*h5

private theorem orbit120 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10427024342496440592244750496854582703771574723185046575196848652100160 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,6,12,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨0,9,1,2,1⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,5,6,12,2⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,9,1,2,7⟩ : Rhombus) (by decide)
  change v 3+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,9,1,2,11⟩ : Rhombus) (by decide)
  change v 4+v 0-v 6-v 0 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,10,4,9,1⟩ : Rhombus) (by decide)
  change v 1+v 5-v 3-v 0 = v 1+v 3-v 1-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h4

private theorem orbit121 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19696156006627394015645020297174910349270351004880015001990152965661248 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,10,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,10,3,4,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 2 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,10,3,4,11⟩ : Rhombus) (by decide)
  change v 3+v 5-v 6-v 3 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨3,8,5,9,5⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 0 = v 1+v 3-v 2-v 1 at h3
  have h4 := row real (⟨3,8,5,9,10⟩ : Rhombus) (by decide)
  change v 1+v 6-v 3-v 2 = v 1+v 3-v 2-v 1 at h4
  have h5 := row real (⟨3,6,4,9,5⟩ : Rhombus) (by decide)
  change v 0+v 5-v 4-v 0 = v 1+v 2-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-6:ℝ)*h1 + (-6:ℝ)*h3 + (3:ℝ)*h4

private theorem orbit122 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 18240350146617649564398749247255616844282534666407057057306192808583744 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,10,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,11,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,2,10,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,11,3,4,12⟩ : Rhombus) (by decide)
  change v 3+v 5-v 6-v 3 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨3,8,5,9,11⟩ : Rhombus) (by decide)
  change v 1+v 6-v 3-v 2 = v 1+v 3-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit123 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8049529196494881087519225667330998054743190740613776311018489901818432 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,11,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,12,3,4,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,11,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,2,11,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,2,11,10⟩ : Rhombus) (by decide)
  change v 0+v 4-v 0-v 5 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨3,8,5,9,12⟩ : Rhombus) (by decide)
  change v 1+v 6-v 3-v 2 = v 1+v 3-v 2-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit126 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 32311601297598746490642680919729504621841794373651499948788092314176 f v) :
    Agrees v [9,13,1,3,7,12,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,7,12,7⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,7,5,6,5⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,1,7,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 3-v 5 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,7,5,6,11⟩ : Rhombus) (by decide)
  change v 3+v 3-v 2-v 6 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨0,7,11,12,3⟩ : Rhombus) (by decide)
  change v 1+v 6-v 1-v 4 = v 8+v 3-v 3-v 3 at h4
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
    linear_combination (7:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3 + (-9:ℝ)*h4
  · change ((9:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2
  · change ((9:ℕ):ℝ)*v 6=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h3

def profiles : List (ℕ × List ℕ) := [
  (2772734670450991494402563347593768689591737656480536075718016474358336, [3,1,4,7,9,12,13]),
  (23638889244577224810622950597992056226992804925557183553884331753415232, [3,1,4,7,9,12,13]),
  (10677842212129143848350157019573196750703225508615934073895527367123520, [3,1,4,7,9,12,13]),
  (1748480276465613207836427697078106386918353871344317238223732548117056, [3,1,4,7,9,13,12]),
  (12532445782503188565232405867080247640680963056109321529950843410653760, [3,1,4,7,9,13,12]),
  (10427024342496440592244750496854582703771574723185046575196848652100160, [3,1,4,7,9,13,12]),
  (19696156006627394015645020297174910349270351004880015001990152965661248, [3,1,4,7,9,12,13]),
  (18240350146617649564398749247255616844282534666407057057306192808583744, [3,1,4,7,9,12,13]),
  (8049529196494881087519225667330998054743190740613776311018489901818432, [3,1,4,7,9,12,13]),
  (32311601297598746490642680919729504621841794373651499948788092314176, [9,13,1,3,7,12,4])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit115 f v real
  · exact orbit116 f v real
  · exact orbit117 f v real
  · exact orbit118 f v real
  · exact orbit119 f v real
  · exact orbit120 f v real
  · exact orbit121 f v real
  · exact orbit122 f v real
  · exact orbit123 f v real
  · exact orbit126 f v real

end Erdos132.ThirteenRigidSpectra08
#print axioms Erdos132.ThirteenRigidSpectra08.calibrated
