import PlanarGram
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Erdos132.ThreeSpokeSharpNine
open Erdos132.PlanarGram Finset

abbrev Axial := ℤ × ℤ

def coord : Fin 11 → Axial :=
  ![(0,0),(2,0),(0,2),(-1,1),(-1,2),(0,1),(1,-1),(1,0),(1,1),(1,2),(-1,0)]

def group : Fin 9 → Fin 4 := ![0,0,0,1,2,3,1,2,1]

def localIx (i : Fin 9) : Fin 11 := ⟨i.val,i.isLt.trans (by decide)⟩

def axial (a b : Axial) : ℤ :=
  (a.1-b.1)^2+(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

def weight (i j : Fin 11) : ℤ := axial (coord i) (coord j)

noncomputable def embed (a : Axial) : Plane :=
  !₂[(2*(a.1:ℝ)+(a.2:ℝ))/4,(a.2:ℝ)*Real.sqrt 3/4]

theorem metric (a b : Axial) : sqDist (embed a) (embed b)=(axial a b : ℝ)/4 := by
  rw [sqDist_coords]
  change ((2*(a.1:ℝ)+(a.2:ℝ))/4-(2*(b.1:ℝ)+(b.2:ℝ))/4)^2+
    ((a.2:ℝ)*Real.sqrt 3/4-(b.2:ℝ)*Real.sqrt 3/4)^2=_
  simp only [axial,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow]
  linear_combination (((a.2:ℝ)-(b.2:ℝ))^2/16)*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

def indexWeight (k : Fin 3) : ℤ := ![1,3,7] k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem integer_table :
    (∀i j : Fin 11,i≠j→0<weight i j) ∧
    (∀i j : Fin 11,weight i j≤12) ∧ weight 9 10=12 ∧
    (∀k : Fin 4,(univ.filter (fun i : Fin 9=>group i=k)).card≤3) ∧
    (∀i j : Fin 9,i≠j→group i=group j→weight (localIx i) (localIx j)=4) ∧
    (∀i j : Fin 9,group i≠group j→
      ∃k : Fin 3,weight (localIx i) (localIx j)=indexWeight k) ∧
    (∀k : Fin 3,∃i j : Fin 9,group i≠group j ∧ weight (localIx i) (localIx j)=indexWeight k) := by
  decide

/-- Eleven actual planar sites. The first nine have four prescribed children,
all intra-child squared distances one, and exactly the three listed cross
squared distances. Sites nine and ten realize the global squared diameter three. -/
theorem witness : ∃ p : Fin 11→Plane, Function.Injective p ∧
    (∀i j,sqDist (p i) (p j)≤3) ∧ sqDist (p 9) (p 10)=3 ∧
    (∀k : Fin 4,(univ.filter (fun i : Fin 9=>group i=k)).card≤3) ∧
    (∀i j : Fin 9,i≠j→group i=group j→sqDist (p (localIx i)) (p (localIx j))=1) ∧
    (∀d : ℝ,(∃i j : Fin 9,group i≠group j ∧ sqDist (p (localIx i)) (p (localIx j))=d) ↔
        d=1/4 ∨ d=3/4 ∨ d=7/4) := by
  let p := fun i=>embed (coord i)
  have w (i j : Fin 11) : sqDist (p i) (p j)=(weight i j : ℝ)/4 := metric _ _
  obtain ⟨positive,bound,large,small,inside,outside,covered⟩ := integer_table
  refine ⟨p,?_,?_,?_,small,?_,?_⟩
  · intro i j eq
    by_contra ne
    have h : (0:ℝ)<(weight i j:ℝ) := by exact_mod_cast positive i j ne
    have z := w i j
    rw [eq] at z
    have zero : sqDist (p j) (p j)=0 := by simp [sqDist]
    rw [zero] at z
    linarith
  · intro i j
    have hi : (weight i j:ℝ)≤12 := by exact_mod_cast bound i j
    rw [w]
    linarith
  · rw [w,large]
    norm_num
  · intro i j ne same
    rw [w,inside i j ne same]
    norm_num
  · intro d
    constructor
    · rintro ⟨i,j,ne,rfl⟩
      obtain ⟨k,hk⟩ := outside i j ne
      rw [w,hk]
      fin_cases k <;> norm_num [indexWeight]
    · intro hd
      have obtainPair (k : Fin 3) (h : (indexWeight k:ℝ)/4=d) :
          ∃i j : Fin 9,group i≠group j ∧ sqDist (p (localIx i)) (p (localIx j))=d := by
        obtain ⟨i,j,ne,hij⟩ := covered k
        exact ⟨i,j,ne,by rw [w,hij,h]⟩
      rcases hd with rfl|rfl|rfl
      · exact obtainPair 0 (by norm_num [indexWeight])
      · exact obtainPair 1 (by norm_num [indexWeight])
      · exact obtainPair 2 (by norm_num [indexWeight])

#print axioms metric
#print axioms witness
end Erdos132.ThreeSpokeSharpNine
