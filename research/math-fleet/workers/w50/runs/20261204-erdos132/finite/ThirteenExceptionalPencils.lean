import RhombusPolarization
import PlanarGram

namespace Erdos132.ThirteenExceptionalPencils
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes key Rhombus Agrees row diagonal)
open Erdos132.PlanarGram (gramPolynomial)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem positive {w c : ℕ} {f : Vertex ↪ Plane} {v : ℕ→ℝ}
    (real : Realizes w f v) (i j : Vertex) (ne : i≠j) (eq : key w i j=c) : 0<v c := by
  have measured := real i j
  rw [eq] at measured
  rw [←measured]
  exact sq_pos_of_pos (dist_pos.mpr (fun h => ne (f.injective h)))

def word124 : ℕ := 19696220800126497926926639269798917507149592725814641582190553992077888

theorem orbit124 (f : Vertex ↪ Plane) (v : ℕ→ℝ) (real : Realizes word124 f v) :
    Agrees v [3,1,4,7,9,12,13] := by
  have z := diagonal real
  have h0 := row real (⟨0,1,2,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,2,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,2,12,4⟩ : Rhombus) (by decide)
  change v 1+v 2-v 3-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,2,12,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 1-v 6 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,2,12,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 0-v 5 = v 8+v 0-v 0-v 0 at h4
  simp only [z] at h0 h1 h2 h3 h4
  have p1 : v 1=(-2:ℝ)*v 0+(1:ℝ)*v 3 := by
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h2
  have p2 : v 2=(-1:ℝ)*v 0+(1:ℝ)*v 3 := by
    linear_combination (1:ℝ)*h2
  have p4 : v 4=(3:ℝ)*v 0+(0:ℝ)*v 3 := by
    linear_combination (-1:ℝ)*h0
  have p5 : v 5=(4:ℝ)*v 0+(0:ℝ)*v 3 := by
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h4
  have p6 : v 6=(2:ℝ)*v 0+(1:ℝ)*v 3 := by
    linear_combination (-1:ℝ)*h1 + (-1:ℝ)*h3
  have gram := Erdos132.PlanarGram.gram_eq_zero (f 0) (f 1) (f 2) (f 3)
  simp only [Erdos132.PlanarGram.sqDist,real 0 1,real 0 2,real 0 3,real 1 2,real 1 3,real 2 3] at gram
  change gramPolynomial (v 0) (v 0) (v 1) (v 0) (v 3) (v 2)=0 at gram
  unfold gramPolynomial at gram
  simp only [p1,p2,p4,p5,p6] at gram
  have pos : 0<v 0 := positive real 0 1 (by decide) (by decide)
  have product : (v 0)^2 * (3*v 3-7*v 0)=0 := by nlinarith only [gram]
  have ratio : 3*v 3-7*v 0=0 := (mul_eq_zero.mp product).resolve_left (pow_ne_zero 2 pos.ne')
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]
  · change ((3:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linarith only [ratio,p1,p2,p4,p5,p6]

def word151 : ℕ := 30768374290079373291504606938789421191324857571732865452409839526464

theorem orbit151 (f : Vertex ↪ Plane) (v : ℕ→ℝ) (real : Realizes word151 f v) :
    0<v 4 ∧ v 0 = 3*v 4 ∧ v 1 = 2*v 4 ∧ v 2 = 4*v 4-v 3 ∧ v 5 = 4*v 4 ∧
    (v 3=(2+Real.sqrt 3)*v 4 ∨ v 3=(2-Real.sqrt 3)*v 4) := by
  have z := diagonal real
  have h0 := row real (⟨0,1,9,12,2⟩ : Rhombus) (by decide)
  change v 0+v 0-v 4-v 5 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨0,1,9,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 4-v 3 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,1,9,12,6⟩ : Rhombus) (by decide)
  change v 3+v 2-v 4-v 1 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨0,1,9,12,9⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h3
  simp only [z] at h0 h1 h2 h3
  have p0 : v 0=(3:ℝ)*v 4+(0:ℝ)*v 3 := by
    linear_combination (-1:ℝ)*h3
  have p1 : v 1=(2:ℝ)*v 4+(0:ℝ)*v 3 := by
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h3
  have p2 : v 2=(4:ℝ)*v 4+(-1:ℝ)*v 3 := by
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3
  have p5 : v 5=(4:ℝ)*v 4+(0:ℝ)*v 3 := by
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h3
  have gram := Erdos132.PlanarGram.gram_eq_zero (f 0) (f 1) (f 3) (f 9)
  simp only [Erdos132.PlanarGram.sqDist,real 0 1,real 0 3,real 0 9,real 1 3,real 1 9,real 3 9] at gram
  change gramPolynomial (v 0) (v 1) (v 4) (v 3) (v 4) (v 4)=0 at gram
  unfold gramPolynomial at gram
  simp only [p0,p1,p2,p5] at gram
  have pos : 0<v 4 := positive real 0 9 (by decide) (by decide)
  have product : v 4*((v 3)^2-4*(v 3)*(v 4)+(v 4)^2)=0 := by nlinarith only [gram]
  have q := (mul_eq_zero.mp product).resolve_left pos.ne'
  have eq : (v 3-(2+Real.sqrt 3)*v 4)*(v 3-(2-Real.sqrt 3)*v 4)=0 := by
    have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    linear_combination q-(v 4)^2*root
  refine ⟨pos,by linarith only [p0],by linarith only [p1],by linarith only [p2],by linarith only [p5],?_⟩
  rcases mul_eq_zero.mp eq with first|second
  · exact Or.inl (sub_eq_zero.mp first)
  · exact Or.inr (sub_eq_zero.mp second)

end Erdos132.ThirteenExceptionalPencils
#print axioms Erdos132.ThirteenExceptionalPencils.orbit124
#print axioms Erdos132.ThirteenExceptionalPencils.orbit151
