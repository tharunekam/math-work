import ThreeSpokeAll

namespace Erdos132.ThreeSpokeBatch
open Erdos132.PlanarGram Erdos132.ThreeSpokeScreen Erdos132.ThreeSpokePositive
open Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokeQuadratic

private theorem off0 (t : ℝ) : (offset 0).atReal t=0 := by norm_num [offset,E.atReal]
private theorem off1 (t : ℝ) : (offset 1).atReal t=1 := by norm_num [offset,E.atReal]
private theorem off2 (t : ℝ) : (offset 2).atReal t=t := by norm_num [offset,E.atReal]

private theorem has_offset {d l B t : ℝ} (h : d∈([l,l+B,l+B*t]:List ℝ)) :
    ∃ k : Fin 3, d=l+B*(offset k).atReal t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact ⟨0,by simpa [off0] using h⟩
  · exact ⟨1,by simpa [off1] using h⟩
  · exact ⟨2,by simpa [off2] using h⟩

/-- The anchor triangle is of one of the three specified internal shapes.
The six outsiders are distinct, meeting all three other children. No
condition on the remaining points is used. -/
theorem two_gap_classification (h : Shape) (o u v : Plane) (X : Fin 6→Plane)
    (xi : Function.Injective X) (child : Fin 6→Fin 3) (surj : Function.Surjective child)
    {l B t : ℝ} (bp : 0<B) (tp : 1<t) (sh : ShapeAt h o u v)
    (spokes : ∀ k:Fin 6, ∀ y∈([o,u,v]:List Plane),
      sqDist (X k) y∈([l,l+B,l+B*t]:List ℝ))
    (internal : ∀k q,k≠q→child k=child q→sqDist (X k) (X q)=1 ∨ sqDist (X k) (X q)=3)
    (external : ∀k q,child k≠child q→sqDist (X k) (X q)∈([l,l+B,l+B*t]:List ℝ)) :
    (l=1/4 ∧ l+B=3/4 ∧ l+B*t=7/4) ∨
    (l=(2-Real.sqrt 3)/2 ∧ l+B=1/2 ∧ l+B*t=(2+Real.sqrt 3)/2) := by
  classical
  have entries (k : Fin 6) : ∃p : Code, Spokes o u v (X k) l B t p := by
    obtain ⟨a,ha⟩ := has_offset (spokes k o (by simp))
    obtain ⟨b,hb⟩ := has_offset (spokes k u (by simp))
    obtain ⟨c,hc⟩ := has_offset (spokes k v (by simp))
    exact ⟨(a,b,c),ha,hb,hc⟩
  choose w hw using entries
  rcases two_palettes all_algebraic all_positive h o u v X xi w child surj bp tp sh hw
      internal (fun k q ne =>has_offset (external k q ne)) with rational|quadratic
  · left
    refine ⟨?_,?_,?_⟩
    · simpa [preset,off0] using rational 0
    · simpa [preset,off1] using rational 1
    · simpa [preset,off2] using rational 2
  · right
    have lo := quadratic 0
    have mi := quadratic 1
    have hi := quadratic 2
    norm_num [preset,embed,rat,off0,off1,off2] at lo mi hi
    exact ⟨by linarith,by linarith,by linarith⟩

#print axioms two_gap_classification
end Erdos132.ThreeSpokeBatch
