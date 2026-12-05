import W57LatticeDiscrete
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Six primitive triangular faces meet at each point of the unit lattice. -/
open Set Metric EuclideanGeometry
open W57.Lattice

namespace W57.Mesh

abbrev Face := Index × Bool

/-- A face is based at its right-angle coordinate corner. The Boolean selects
the positive or negative coordinate directions in the lattice basis. -/
def horizontal (f : Face) : Index := (f.1.1 + (if f.2 then -1 else 1),f.1.2)
def vertical (f : Face) : Index := (f.1.1,f.1.2 + (if f.2 then -1 else 1))
def vertices (f : Face) : Finset Index := {f.1,horizontal f,vertical f}

def incident (z : Index) : Finset Face :=
  { (z,false), ((z.1-1,z.2),false), ((z.1,z.2-1),false),
    (z,true), ((z.1+1,z.2),true), ((z.1,z.2+1),true) }

theorem card_vertices (f : Face) : (vertices f).card = 3 := by
  obtain ⟨⟨i,j⟩,b⟩ := f
  cases b <;> simp [vertices,horizontal,vertical,Prod.ext_iff]

theorem card_incident (z : Index) : (incident z).card = 6 := by
  obtain ⟨i,j⟩ := z
  simp [incident,Finset.card_insert_eq_ite,Prod.ext_iff] <;> (try split_ifs) <;> omega

theorem incident_iff (z : Index) (f : Face) : f ∈ incident z ↔ z ∈ vertices f := by
  obtain ⟨x,y⟩ := z
  obtain ⟨⟨i,j⟩,b⟩ := f
  cases b <;> simp [incident,vertices,horizontal,vertical,Prod.ext_iff] <;> omega

theorem face_distances (f : Face) :
    dist (point f.1) (point (horizontal f)) = 1 ∧
    dist (point f.1) (point (vertical f)) = 1 ∧
    dist (point (horizontal f)) (point (vertical f)) = 1 := by
  have launch (x y : Index) (h : quad x y = 1) : dist (point x) (point y) = 1 := by
    have hs := dist_point_sq x y
    rw [h, Int.cast_one] at hs
    nlinarith [dist_nonneg (x := point x) (y := point y)]
  obtain ⟨⟨i,j⟩,b⟩ := f
  cases b <;> refine ⟨launch _ _ ?_,launch _ _ ?_,launch _ _ ?_⟩ <;>
    simp [quad,horizontal,vertical] <;> ring

def touched (X : Finset Index) : Finset Face := X.biUnion incident

theorem count_touched (X : Finset Index)
    (hfree : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X,
      dist (point a) (point b) = 1 ∧ dist (point a) (point c) = 1 ∧ dist (point b) (point c) = 1) :
    3 * X.card ≤ (touched X).card := by
  classical
  let F := touched X
  let edge (z : Index) (f : Face) := f ∈ incident z
  have hlow (z : Index) (hz : z ∈ X) : 6 ≤ (F.bipartiteAbove edge z).card := by
    have hsub : incident z ⊆ F.bipartiteAbove edge z := by
      intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨z,hz,hf⟩,hf⟩
    simpa only [card_incident] using Finset.card_le_card hsub
  have hupp (f : Face) (_hf : f ∈ F) : (X.bipartiteBelow edge f).card ≤ 2 := by
    let H := X.bipartiteBelow edge f
    change H.card ≤ 2
    have hsub : H ⊆ vertices f := by
      intro z hz
      exact (incident_iff z f).mp (Finset.mem_filter.mp hz).2
    by_contra! hlt
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_vertices]; omega)
    have hx (z : Index) (hz : z ∈ vertices f) : z ∈ X := by
      rw [← heq] at hz
      exact (Finset.mem_filter.mp hz).1
    exact hfree ⟨f.1,hx _ (by simp [vertices]), horizontal f,hx _ (by simp [vertices]),
      vertical f,hx _ (by simp [vertices]),face_distances f⟩
  have hh : X.card * 6 ≤ F.card * 2 := Finset.card_mul_le_card_mul edge hlow hupp
  change 3 * X.card ≤ F.card
  omega

#print axioms count_touched
#print axioms face_distances
end W57.Mesh
