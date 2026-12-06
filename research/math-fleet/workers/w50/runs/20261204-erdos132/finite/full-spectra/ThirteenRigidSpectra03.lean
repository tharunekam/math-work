import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra03

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit038 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19633905598596835036949612324097101131763969756459501894610426661966336 f v) :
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

private theorem orbit040 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12628523729281624371867430474823355501682237466562300374468394515173888 f v) :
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

private theorem orbit041 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 14812279412534702283753439783173797070960308796647721255740360496255488 f v) :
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

private theorem orbit042 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8739617229872423474977843108888595656275768230731245384698886134698496 f v) :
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

private theorem orbit043 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 19633905587750334257472095146651486202590404047356329599632705048285696 f v) :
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

private theorem orbit044 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5830412907024318717441899718134632106939491207988304165319689413595648 f v) :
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

private theorem orbit045 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8014168590277396629327909026485073676217562538073725046591655394677248 f v) :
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
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h2 + (-9:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5

private theorem orbit046 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15744999101196245395421824076753923166435239916498022285875229480718848 f v) :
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

private theorem orbit048 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12199419151591221072889313048233848507852381486487707692963995650162752 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,12,8,11,7⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨4,10,7,12,1⟩ : Rhombus) (by decide)
  change v 3+v 6-v 0-v 2 = v 0+v 3-v 2-v 3 at h4
  have h5 := row real (⟨1,9,4,6,10⟩ : Rhombus) (by decide)
  change v 6+v 0-v 5-v 0 = v 0+v 4-v 0-v 2 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (5:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (7:ℝ)*h4

private theorem orbit050 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 10420483920675736261310834273889551265222454247349032436140434940035136 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,6,8,12,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨0,12,8,11,7⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨1,9,4,6,10⟩ : Rhombus) (by decide)
  change v 6+v 4-v 1-v 0 = v 0+v 4-v 0-v 2 at h4
  have h5 := row real (⟨2,7,5,10,1⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 0+v 2-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (9:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (12:ℝ)*h2 + (5:ℝ)*h3 + (7:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (7:ℝ)*h4

def profiles : List (ℕ × List ℕ) := [
  (19633905598596835036949612324097101131763969756459501894610426661966336, [3,1,4,9,12,7,13]),
  (12628523729281624371867430474823355501682237466562300374468394515173888, [3,1,4,9,12,7,13]),
  (14812279412534702283753439783173797070960308796647721255740360496255488, [3,1,4,9,12,7,13]),
  (8739617229872423474977843108888595656275768230731245384698886134698496, [3,1,4,9,12,7,13]),
  (19633905587750334257472095146651486202590404047356329599632705048285696, [3,1,4,9,12,7,13]),
  (5830412907024318717441899718134632106939491207988304165319689413595648, [3,1,4,9,12,7,13]),
  (8014168590277396629327909026485073676217562538073725046591655394677248, [3,1,4,9,12,7,13]),
  (15744999101196245395421824076753923166435239916498022285875229480718848, [3,1,4,9,12,7,13]),
  (12199419151591221072889313048233848507852381486487707692963995650162752, [7,9,3,1,4,12,13]),
  (10420483920675736261310834273889551265222454247349032436140434940035136, [7,9,3,1,4,12,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit038 f v real
  · exact orbit040 f v real
  · exact orbit041 f v real
  · exact orbit042 f v real
  · exact orbit043 f v real
  · exact orbit044 f v real
  · exact orbit045 f v real
  · exact orbit046 f v real
  · exact orbit048 f v real
  · exact orbit050 f v real

end Erdos132.ThirteenRigidSpectra03
#print axioms Erdos132.ThirteenRigidSpectra03.calibrated
