import TenAnchorPhysicalStep

namespace Erdos132.FiveColourAnchor
open Erdos132.FiveColourEmbedding (hue label_hue)
open Erdos132.PatternRestriction (label)

/-- The finite signed integer positives and the physical theorem use exactly the
same low-three-bit upper-triangular five-hue source graph. -/
theorem model_agrees_with_geometry (w : Nat) (i j : Fin 10) :
    label (hue (n:=10) (k:=5) w) i j = readModel w i j := by
  rw [label_hue]
  rfl

theorem physical_maps {tag : Bool} {rows : List PackedWitness} {fresh targets : List Nat}
    (keys : rows.map PackedWitness.card = fresh)
    (pass : rows.all (fun r => tested tag r && decide (r.word ∈ targets)) = true) :
    ∀ z ∈ fresh, ∃ w ∈ targets,
      Nonempty (Relabelling (label (hue (n:=10) (k:=5) w)) (stored tag z)) := by
  intro z hz
  rw [← keys] at hz
  obtain ⟨w,hw,⟨r⟩⟩ := maps_of_records pass z hz
  refine ⟨w,hw,⟨⟨r.site,r.hue,r.site_inj,r.hue_inj,?_⟩⟩⟩
  intro i j ij
  rw [model_agrees_with_geometry]
  exact r.edges i j ij

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.physical_maps
