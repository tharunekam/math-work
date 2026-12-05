import ExtensionAnchors
import AnchorCoverCore

namespace Erdos132.AnchorCovers

open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane)
open Erdos132.ExtensionAnchors (det)

theorem geometric_selected {n need : ℕ} (g : Fin n ↪ Plane) (triangles : List (Triple n))
    (certificate : covers need triangles=true)
    (areas : ∀ t ∈ triangles, det (g t.a) (g t.b) (g t.c)≠0)
    (T : Finset Plane) (sub : T⊆univ.map g) (large : need≤T.card) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, det a b c≠0 ∧
      ∃ t ∈ triangles, g t.a=a ∧ g t.b=b ∧ g t.c=c := by
  classical
  let J := univ.filter fun i => g i∈T
  have represented : J.map g=T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (sub hx)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have size : J.card=T.card := by rw [← represented,card_map]
  obtain ⟨t,listed,ha,hb,hc⟩ := select certificate J (size.symm ▸ large)
  exact ⟨_,(mem_filter.mp ha).2,_,(mem_filter.mp hb).2,_,(mem_filter.mp hc).2,areas t listed,t,listed,rfl,rfl,rfl⟩

end Erdos132.AnchorCovers
#print axioms Erdos132.AnchorCovers.geometric_selected
