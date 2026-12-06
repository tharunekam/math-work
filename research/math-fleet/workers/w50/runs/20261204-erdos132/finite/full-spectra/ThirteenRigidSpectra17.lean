import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra17

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit240 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17254389412357767216335974401907758578183496244679355937629272581382152 f v) :
    Agrees v [4,1,7,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,10⟩ : Rhombus) (by decide)
  change v 3+v 2-v 2-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,7,2,11,8⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨3,6,7,9,4⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 3 = v 0+v 1-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit241 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17793693452304377371734640447119886349421828950751194145368667068866568 f v) :
    Agrees v [4,1,7,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,11⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,7,2,11,8⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨1,12,8,10,3⟩ : Rhombus) (by decide)
  change v 0+v 6-v 4-v 2 = v 0+v 2-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit242 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17793686870687943897563013858913015974968092890798012789329199983009800 f v) :
    Agrees v [4,1,7,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,11⟩ : Rhombus) (by decide)
  change v 2+v 3-v 2-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨2,10,5,6,11⟩ : Rhombus) (by decide)
  change v 3+v 2-v 1-v 6 = v 1+v 3-v 2-v 1 at h4
  have h5 := row real (⟨1,12,8,10,3⟩ : Rhombus) (by decide)
  change v 0+v 6-v 4-v 2 = v 0+v 2-v 2-v 3 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-4:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-8:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit243 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17254449457556211448790178180197832074577710117640066115584307069493256 f v) :
    Agrees v [4,1,7,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,10⟩ : Rhombus) (by decide)
  change v 3+v 1-v 1-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,7,2,12,8⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨3,6,7,9,4⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 3 = v 0+v 1-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit244 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 269683057251247078562164190290355536704666005687215635448353373069320 f v) :
    Agrees v [4,1,7,3,9,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,10⟩ : Rhombus) (by decide)
  change v 3+v 1-v 1-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,7,2,12,8⟩ : Rhombus) (by decide)
  change v 2+v 5-v 2-v 6 = v 8+v 1-v 1-v 1 at h4
  have h5 := row real (⟨3,6,7,9,4⟩ : Rhombus) (by decide)
  change v 5+v 3-v 4-v 3 = v 0+v 1-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit245 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17254382650971424975484337530229877457122879241382369007991716353187848 f v) :
    Agrees v [4,1,7,9,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,11⟩ : Rhombus) (by decide)
  change v 2+v 4-v 2-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨3,9,5,7,10⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 6 = v 0+v 1-v 2-v 1 at h4
  have h5 := row real (⟨1,10,5,8,3⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 3 = v 0+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-8:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit246 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 269616250666460605256323540322400919249825225909195021441527682736136 f v) :
    Agrees v [4,1,7,9,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,11⟩ : Rhombus) (by decide)
  change v 4+v 2-v 2-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨3,9,5,7,10⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 6 = v 0+v 1-v 2-v 1 at h4
  have h5 := row real (⟨1,10,5,8,3⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 3 = v 0+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-8:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit247 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 269635983464314172853732596188418347284546626328072172426174853849096 f v) :
    Agrees v [4,1,7,9,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,11⟩ : Rhombus) (by decide)
  change v 4+v 1-v 1-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨3,9,5,7,10⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 6 = v 0+v 1-v 2-v 1 at h4
  have h5 := row real (⟨1,10,5,8,3⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 3 = v 0+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-8:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit248 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19680797583812284428311627578161678724450066376376377771181460525719560 f v) :
    Agrees v [4,1,7,9,3,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,7,9,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,4,2⟩ : Rhombus) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,2,7,9,11⟩ : Rhombus) (by decide)
  change v 4+v 1-v 1-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨3,9,5,7,10⟩ : Rhombus) (by decide)
  change v 2+v 0-v 1-v 6 = v 0+v 1-v 2-v 1 at h4
  have h5 := row real (⟨1,10,5,8,3⟩ : Rhombus) (by decide)
  change v 0+v 2-v 4-v 3 = v 0+v 3-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((4:ℕ):ℝ)*v 0=((4:ℕ):ℝ)*v 0
    rfl
  · change ((4:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 2=((7:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h5
  · change ((4:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h3
  · change ((4:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-8:ℝ)*h2 + (5:ℝ)*h3 + (-4:ℝ)*h4

private theorem orbit249 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16394214590737652205031031657934512613263935319524332357519803205591048 f v) :
    Agrees v [7,3,4,1,13,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,8,7,12,2⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,8,7,12,6⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨1,5,7,10,8⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 0+v 2-v 3-v 4 at h3
  have h4 := row real (⟨1,3,9,11,5⟩ : Rhombus) (by decide)
  change v 1+v 5-v 2-v 0 = v 0+v 0-v 2-v 5 at h4
  have h5 := row real (⟨1,7,3,5,10⟩ : Rhombus) (by decide)
  change v 1+v 5-v 6-v 1 = v 0+v 3-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((7:ℕ):ℝ)*v 4=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h0 + (-3/2:ℝ)*h1 + (-3/2:ℝ)*h2 + (7/2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1/2:ℝ)*h0 + (-11/2:ℝ)*h1 + (3/2:ℝ)*h2 + (7/2:ℝ)*h4 + (-7:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (17254389412357767216335974401907758578183496244679355937629272581382152, [4,1,7,3,9,12,13]),
  (17793693452304377371734640447119886349421828950751194145368667068866568, [4,1,7,3,9,12,13]),
  (17793686870687943897563013858913015974968092890798012789329199983009800, [4,1,7,3,9,12,13]),
  (17254449457556211448790178180197832074577710117640066115584307069493256, [4,1,7,3,9,12,13]),
  (269683057251247078562164190290355536704666005687215635448353373069320, [4,1,7,3,9,12,13]),
  (17254382650971424975484337530229877457122879241382369007991716353187848, [4,1,7,9,3,12,13]),
  (269616250666460605256323540322400919249825225909195021441527682736136, [4,1,7,9,3,12,13]),
  (269635983464314172853732596188418347284546626328072172426174853849096, [4,1,7,9,3,12,13]),
  (19680797583812284428311627578161678724450066376376377771181460525719560, [4,1,7,9,3,12,13]),
  (16394214590737652205031031657934512613263935319524332357519803205591048, [7,3,4,1,13,9,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit240 f v real
  · exact orbit241 f v real
  · exact orbit242 f v real
  · exact orbit243 f v real
  · exact orbit244 f v real
  · exact orbit245 f v real
  · exact orbit246 f v real
  · exact orbit247 f v real
  · exact orbit248 f v real
  · exact orbit249 f v real

end Erdos132.ThirteenRigidSpectra17
#print axioms Erdos132.ThirteenRigidSpectra17.calibrated
