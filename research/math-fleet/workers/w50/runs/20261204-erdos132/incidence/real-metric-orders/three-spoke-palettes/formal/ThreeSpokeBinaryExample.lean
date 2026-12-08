import ThreeSpokeSharpNine

namespace Erdos132.BinarySpokeExample
open Erdos132.PlanarGram Erdos132.ThreeSpokeSharpNine Finset

/-- Three alternating vertices of the unit regular hexagon as pins, with
the center and the other three vertices as the four observers. -/
def vertex : Fin 7→Axial := ![(2,0),(-2,2),(0,-2),(0,0),(-2,0),(2,-2),(0,2)]
def child : Fin 7→Fin 4 := ![0,0,0,1,2,2,2]
def wt (i j : Fin 7) : ℤ := axial (vertex i) (vertex j)

private theorem table :
    (∀i j : Fin 7,i≠j→0<wt i j) ∧
    (∀i j : Fin 7,i≠j→child i=child j→wt i j=12) ∧
    (∀i j : Fin 7,child i≠child j→wt i j=4 ∨ wt i j=16) ∧
    (∀k : Fin 4,(univ.filter (fun i : Fin 7=>child i=k)).card≤3) := by decide

theorem witness : ∃p : Fin 7→Plane,Function.Injective p ∧
    (∀i j,i≠j→child i=child j→sqDist (p i) (p j)=3) ∧
    (∀i j,child i≠child j→sqDist (p i) (p j)=1 ∨ sqDist (p i) (p j)=4) ∧
    (∀k : Fin 4,(univ.filter (fun i : Fin 7=>child i=k)).card≤3) ∧
    ((univ.filter (fun i : Fin 7=>child i=0)).card=3) ∧
    sqDist (p 0) (p 3)=1 ∧ sqDist (p 0) (p 4)=4 := by
  let p := fun i=>embed (vertex i)
  have eq (i j : Fin 7) : sqDist (p i) (p j)=(wt i j:ℝ)/4 := metric _ _
  obtain ⟨pos,same,cross,small⟩ := table
  refine ⟨p,?_,?_,?_,small,by decide,?_,?_⟩
  · intro i j equals
    by_contra ne
    have h : (0:ℝ)<(wt i j:ℝ) := by exact_mod_cast pos i j ne
    have t := eq i j
    rw [equals,show sqDist (p j) (p j)=0 by simp [sqDist]] at t
    linarith
  · intro i j ne h
    rw [eq,same i j ne h]
    norm_num
  · intro i j h
    rcases cross i j h with t|t <;> rw [eq,t] <;> norm_num
  · rw [eq,show wt 0 3=4 by decide]
    norm_num
  · rw [eq,show wt 0 4=16 by decide]
    norm_num

#print axioms witness
end Erdos132.BinarySpokeExample
