import ThreeSpokeSharpNine

namespace Erdos132.ThreeSpokeSharpTwelve
open Erdos132.PlanarGram Erdos132.ThreeSpokeSharpNine Finset

def site : Fin 12→Axial := ![(0,0),(0,1),(0,2),(1,-1),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(3,-1),(3,0)]
def child : Fin 12→Fin 4 := ![0,1,0,3,2,3,2,1,0,1,3,2]
def sqCode : Fin 4→ℤ := ![1,3,7,9]
def wt (i j : Fin 12) := axial (site i) (site j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem table :
    (∀i j : Fin 12,i≠j→0<wt i j) ∧
    (∀k : Fin 4,(univ.filter (fun i : Fin 12=>child i=k)).card=3) ∧
    (∀i j : Fin 12,i≠j→child i=child j→wt i j=4) ∧
    (∀i j : Fin 12,child i≠child j→∃k,wt i j=sqCode k) ∧
    (∀k : Fin 4,∃i j : Fin 12,i.val<10 ∧ j.val<10 ∧ child i≠child j ∧ wt i j=sqCode k) := by decide

/-- Four disjoint unit equilateral triangles. Every prefix of size ten,
eleven or twelve has exactly four distinct cross squared distances. -/
theorem witness : ∃p : Fin 12→Plane, Function.Injective p ∧
    (∀k : Fin 4,(univ.filter (fun i : Fin 12=>child i=k)).card=3) ∧
    (∀i j,i≠j→child i=child j→sqDist (p i) (p j)=1) ∧
    (∀n : ℕ,10≤n→n≤12→∀d : ℝ,
      (∃i j : Fin 12,i.val<n ∧ j.val<n ∧ child i≠child j ∧ sqDist (p i) (p j)=d) ↔
        d=1/4 ∨ d=3/4 ∨ d=7/4 ∨ d=9/4) := by
  let p := fun i=>embed (site i)
  have eq (i j : Fin 12) : sqDist (p i) (p j)=(wt i j:ℝ)/4 := metric _ _
  obtain ⟨pos,three,inside,outside,all⟩ := table
  refine ⟨p,?_,three,?_,?_⟩
  · intro i j e
    by_contra ne
    have h : (0:ℝ)<(wt i j:ℝ) := by exact_mod_cast pos i j ne
    have zero := eq i j
    rw [e,show sqDist (p j) (p j)=0 by simp [sqDist]] at zero
    linarith
  · intro i j ne same
    rw [eq,inside i j ne same]
    norm_num
  · intro n hn _ d
    constructor
    · rintro ⟨i,j,_,_,ne,rfl⟩
      obtain ⟨k,h⟩ := outside i j ne
      rw [eq,h]
      fin_cases k <;> norm_num [sqCode]
    · intro hd
      have atLevel (k : Fin 4) (val : (sqCode k:ℝ)/4=d) :
          ∃i j : Fin 12,i.val<n ∧ j.val<n ∧ child i≠child j ∧ sqDist (p i) (p j)=d := by
        obtain ⟨i,j,lt,lt',ne,h⟩ := all k
        exact ⟨i,j,lt.trans_le hn,lt'.trans_le hn,ne,by rw [eq,h,val]⟩
      rcases hd with rfl|rfl|rfl|rfl
      · exact atLevel 0 (by norm_num [sqCode])
      · exact atLevel 1 (by norm_num [sqCode])
      · exact atLevel 2 (by norm_num [sqCode])
      · exact atLevel 3 (by norm_num [sqCode])

#print axioms witness
end Erdos132.ThreeSpokeSharpTwelve
