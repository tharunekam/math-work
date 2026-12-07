import NineMatchingDegrees

namespace Erdos132.NineMatchingDegrees
open Finset Erdos132.PlanarGram Erdos132.RareEdgeDeletion Erdos132.NinePhysicalDeletion
open Erdos132.DoubleMatchingSelection (endpoint)
open scoped Classical

/-- With equally many outside sites and matching edges, hitting every edge
forces each edge to cross: two outside endpoints on the same edge would
leave another outside vertex to hit an edge twice. -/
theorem all_cross {A D : Finset Plane} {d : ℝ} {F : Edges} (family : Orientation A d F)
    (matching : ¬Adjacent F) (number : F.card=D.card)
    (covers : ∀e∈F,e.1∈D ∨ e.2∈D) :
    ∀e∈F,(e.1∈D ∧ e.2∈A\D) ∨ (e.2∈D ∧ e.1∈A\D) := by
  classical
  let pick (e : Plane×Plane) := if e.1∈D then e.1 else e.2
  have property (e : Plane×Plane) (mem : e∈F) : pick e∈D ∧ endpoint (pick e) e := by
    by_cases h : e.1∈D
    · exact ⟨by simpa [pick,h],Or.inl (by simp [pick,h])⟩
    · exact ⟨by simpa [pick,h] using (covers e mem).resolve_left h,Or.inr (by simp [pick,h])⟩
  have inject : Set.InjOn pick (F : Set (Plane×Plane)) := by
    intro e he f hf eq
    by_contra diff
    exact matching ⟨e,he,f,hf,diff,pick e,(property e he).2,eq.symm ▸ (property f hf).2⟩
  have imageEq : F.image pick=D := by
    apply eq_of_subset_of_card_le
    · rintro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (property e he).1
    · rw [card_image_of_injOn inject,number]
  have only {e : Plane×Plane} (mem : e∈F) {x : Plane} (inD : x∈D) (tip : endpoint x e) :
      x=pick e := by
    obtain ⟨f,hf,eq⟩ := mem_image.mp (imageEq.symm ▸ inD)
    have same : e=f := by
      by_contra ne
      exact matching ⟨e,mem,f,hf,ne,x,tip,eq ▸ (property f hf).2⟩
    simpa only [←same] using eq.symm
  intro e mem
  obtain ⟨one,two,diff,_⟩ := family.edge mem
  rcases covers e mem with a|b
  · refine Or.inl ⟨a,mem_sdiff.mpr ⟨two,?_⟩⟩
    intro b
    exact diff ((only mem a (Or.inl rfl)).trans (only mem b (Or.inr rfl)).symm)
  · refine Or.inr ⟨b,mem_sdiff.mpr ⟨one,?_⟩⟩
    intro a
    exact diff ((only mem a (Or.inl rfl)).trans (only mem b (Or.inr rfl)).symm)

end Erdos132.NineMatchingDegrees
#print axioms Erdos132.NineMatchingDegrees.all_cross
