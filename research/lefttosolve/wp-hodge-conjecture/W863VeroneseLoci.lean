import W863Veronese
import W863VeronesePreimage

/-! The inverse image operation is taken on full projective space. It is an
exact inverse on subsets of the Veronese variety; outside that variety,
an arbitrary upstairs set is restricted to its actual intersection. -/
namespace W863Veronese

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagGeometry W863SegreCalculus

variable {n : ℕ}

theorem preimage_mono {Y Z : Set (HSpace (dim n n))} (sub : Y ⊆ Z) :
    preimage Y ⊆ preimage Z := fun _ hx => ⟨hx.1,sub hx.2⟩

theorem square_injective_on_full {x y : HSpace n} (hx : x ∈ Full n) (hy : y ∈ Full n)
    (same : matrixTensor x x = matrixTensor y y) : x = y :=
  (leftTrace_matrixTensor x x (trace_projectivize ⊤ ⟨x,hx⟩)).symm.trans
    ((congrArg (leftTrace n n) same).trans
      (leftTrace_matrixTensor y y (trace_projectivize ⊤ ⟨y,hy⟩)))

theorem preimage_image {X : Set (HSpace n)} (sub : X ⊆ Full n) : preimage (image X) = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eqn⟩ := hx.2
    exact (square_injective_on_full (sub hy) hx.1 eqn) ▸ hy
  · intro hx
    exact ⟨sub hx,x,hx,rfl⟩

theorem image_preimage (Y : Set (HSpace (dim n n))) :
    image (preimage Y) = Y ∩ variety n := by
  ext M
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.2,x,hx.1,rfl⟩
  · rintro ⟨hM,x,hx,rfl⟩
    exact ⟨x,⟨hx,hM⟩,rfl⟩

theorem preimage_subset_of_subset_image {Y : Set (HSpace (dim n n))} {X : Set (HSpace n)}
    (sub : Y ⊆ image X) (full : X ⊆ Full n) : preimage Y ⊆ X := by
  rw [← preimage_image full]
  exact preimage_mono sub

theorem trace_mapsTo_preimage {Y : Set (HSpace (dim n n))} (sub : Y ⊆ variety n) :
    Set.MapsTo (leftTrace n n) Y (preimage Y) := by
  intro M hM
  have recovers := trace_mem (Full n) (fun x hx => trace_projectivize ⊤ ⟨x,hx⟩) (sub hM)
  refine ⟨recovers.1, ?_⟩
  change matrixTensor (leftTrace n n M) (leftTrace n n M) ∈ Y
  rwa [recovers.2]

end W863Veronese
