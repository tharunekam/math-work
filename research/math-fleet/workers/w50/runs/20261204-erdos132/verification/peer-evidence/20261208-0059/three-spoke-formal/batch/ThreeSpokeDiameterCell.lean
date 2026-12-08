import DiameterSeparation
import ThreeSpokeFourCell

namespace Erdos132.ThreeSpokeBatch
open Erdos132.PlanarGram OMA.S_erdos_132

/-- A diameter edge disjoint from the selected cell excludes its all-diameter
triangles. This supplies the short-side condition solely from the physical
upper bound and the two external endpoints. -/
theorem short_from_diameter (A S : Finset Plane) (sub : S⊆A) (g : Plane→Fin 4)
    {c : ℝ} (pc : 0<c) (bound : ∀x∈A,∀y∈A,c^2*sqDist x y≤3)
    {a b : Plane} (ha : a∈A) (hb : b∈A) (ab : a≠b) (diam : c^2*sqDist a b=3)
    (outa : a∉S) (outb : b∉S)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (v : Fin 3→Plane) (vi : Function.Injective v) (vs : ∀i,v i∈S)
    (same : ∀i,g (v i)=g (v 0)) :
    ∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1 := by
  classical
  by_contra no
  have pos : 0<c^2 := sq_pos_of_pos pc
  have eq3 {x y : Plane} (h : c^2*sqDist x y=3) : sqDist x y=3/c^2 :=
    (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans h)
  apply Erdos132.DiameterSeparation.no_diameter_triangle_outside_edge A (3/c^2)
    (fun x hx y hy=>(le_div_iff₀ pos).mpr (by rw [mul_comm]; exact bound x hx y hy))
    a b v ha hb (fun i=>sub (vs i)) ab (eq3 diam)
    (fun i e=>outa (e.symm ▸ vs i)) (fun i e=>outb (e.symm ▸ vs i))
  intro i j ne
  rcases inside _ (vs i) _ (vs j) (fun e=>ne (vi e)) ((same i).trans (same j).symm) with h|h
  · exact (no ⟨i,j,ne,h⟩).elim
  · exact eq3 h

/-- This is a canonically rare three-bank distance below the short internal
level in a real three-grade palette with a disjoint realized diameter. -/
theorem actual_four_cell_diameter {ι : Type*} (A S : Finset Plane) (sub : S⊆A)
    (region : Plane→ι) (g : Plane→Fin 4) (c : ℝ) (pc : 0<c)
    (bound : ∀x∈A,∀y∈A,c^2*sqDist x y≤3) {a b : Plane}
    (ha : a∈A) (hb : b∈A) (ab : a≠b) (diam : c^2*sqDist a b=3) (outa : a∉S) (outb : b∉S)
    (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k) {l m u : ℝ} (lm : l<m) (mu : m<u)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈([l,m,u]:List ℝ))
    (same : ∀x∈A,∀y∈A,c^2*sqDist x y∈([l,m,u]:List ℝ)→region x=region y)
    (within : ∀x∈A,∀y∈A,x≠y→region x=region y→c^2*sqDist x y∈([1,3,l,m,u]:List ℝ))
    (attained : ∀z∈([l,m,u]:List ℝ),∃x∈A,∃y∈A,x≠y ∧ c^2*sqDist x y=z) :
    ∃z∈([l,m,u]:List ℝ),z<1 ∧ Real.sqrt z/c∈rareDistances A :=
  actual_four_cell A S region g c pc many small occ lm mu inside outside
    (short_from_diameter A S sub g pc bound ha hb ab diam outa outb inside) same within attained

#print axioms short_from_diameter
#print axioms actual_four_cell_diameter
end Erdos132.ThreeSpokeBatch
