import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra02

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit026 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 23111436762195359556303275305340903679598237844693479098229740181393920 f v) :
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

private theorem orbit027 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5830097778088079100184641617825425185667780317883236912919708709163520 f v) :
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
  have h5 := row real (⟨2,12,9,11,6⟩ : Rhombus) (by decide)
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

private theorem orbit028 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17908153897826677763034780672847416536708526124154161060466158913720832 f v) :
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

private theorem orbit030 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 546787453112825334738921555813872319714860108687190636879140016361984 f v) :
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
  have h5 := row real (⟨3,9,11,12,1⟩ : Rhombus) (by decide)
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

private theorem orbit031 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14808599243249389874635753623149108430782372140070787989685523389092352 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,10,11,12,11⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 4 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨4,10,5,9,1⟩ : Rhombus) (by decide)
  change v 1+v 6-v 2-v 5 = v 1+v 2-v 1-v 1 at h5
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
    linear_combination (1:ℝ)*h0 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit032 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8735937060587111065860156948863907016097831574154312118644049027535360 f v) :
    Agrees v [3,1,4,9,12,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,4⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,7,3⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,11,10,12,10⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 4 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨0,1,4,8,7⟩ : Rhombus) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,2,3,7,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 0-v 0-v 0 at h4
  have h5 := row real (⟨4,9,5,12,6⟩ : Rhombus) (by decide)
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
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h2 + (-9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-9:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit033 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4028313902077789845581444471260533912579533509705921431371304025461248 f v) :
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
  have h5 := row real (⟨1,8,4,10,2⟩ : Rhombus) (by decide)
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

private theorem orbit035 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2275904211104389946030327769905559495915376275251796671188984869687808 f v) :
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
  have h5 := row real (⟨1,8,4,10,2⟩ : Rhombus) (by decide)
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

private theorem orbit036 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 21386315289570234936500729025452075548428126990913626654792745817739776 f v) :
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
  have h5 := row real (⟨1,8,4,10,2⟩ : Rhombus) (by decide)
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

private theorem orbit037 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5830412892160595427240784303505853417610446707145981108273345401459200 f v) :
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
  have h5 := row real (⟨1,8,4,10,2⟩ : Rhombus) (by decide)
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

def profiles : List (ℕ × List ℕ) := [
  (23111436762195359556303275305340903679598237844693479098229740181393920, [3,1,4,9,12,7,13]),
  (5830097778088079100184641617825425185667780317883236912919708709163520, [3,1,4,9,12,7,13]),
  (17908153897826677763034780672847416536708526124154161060466158913720832, [3,1,4,9,12,7,13]),
  (546787453112825334738921555813872319714860108687190636879140016361984, [3,1,4,9,12,7,13]),
  (14808599243249389874635753623149108430782372140070787989685523389092352, [3,1,4,9,12,7,13]),
  (8735937060587111065860156948863907016097831574154312118644049027535360, [3,1,4,9,12,7,13]),
  (4028313902077789845581444471260533912579533509705921431371304025461248, [3,1,4,9,12,7,13]),
  (2275904211104389946030327769905559495915376275251796671188984869687808, [3,1,4,9,12,7,13]),
  (21386315289570234936500729025452075548428126990913626654792745817739776, [3,1,4,9,12,7,13]),
  (5830412892160595427240784303505853417610446707145981108273345401459200, [3,1,4,9,12,7,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit026 f v real
  · exact orbit027 f v real
  · exact orbit028 f v real
  · exact orbit030 f v real
  · exact orbit031 f v real
  · exact orbit032 f v real
  · exact orbit033 f v real
  · exact orbit035 f v real
  · exact orbit036 f v real
  · exact orbit037 f v real

end Erdos132.ThirteenRigidSpectra02
#print axioms Erdos132.ThirteenRigidSpectra02.calibrated
