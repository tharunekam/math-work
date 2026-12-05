import RayShape
import PrivateOriginal

/-! Three complete boundary cases with the registered endpoint conclusion. -/
namespace Green17ThinCanonical
open Green17Private Green17Dyadic

theorem geometric_ray_exclusions (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (last : r (Fin.ofNat 278 277)=false) (penult : r (Fin.ofNat 278 276)=false) :
    (¬HasBoundaryRow (extend139 r) 4 16) ∧ (¬HasBoundaryRow (extend139 r) 5 16) ∧
    (HasBoundaryRow (extend139 r) 6 8 → Conclusion r) := by
  have hits := original139 r hr hb
  refine ⟨excludes_4_16 _ hits penult,excludes_5_16 _ hits last,?_⟩
  intro ray
  obtain ⟨first,second⟩ := blocks_6_8 _ hits ray
  refine ⟨⟨136,by decide⟩,by decide,?_⟩
  intro t
  have opt : t.val=0 ∨ t.val=1 := by omega
  rcases opt with y|y
  · change r (Fin.ofNat 278 (278-(2-t.val)*136))=true
    rw [y]
    exact first
  · change r (Fin.ofNat 278 (278-(2-t.val)*136))=true
    rw [y]
    exact second

#print axioms Green17Private.next_red
#print axioms geometric_ray_exclusions
end Green17ThinCanonical
