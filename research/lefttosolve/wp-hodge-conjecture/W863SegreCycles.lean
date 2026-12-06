import W863ChainFlags
import W863SegreSkeleton
import W863ProductTransport

/-!
# The registered support conclusion on a product of two projective spaces

Every finite smooth rational cycle of real degree 2k in the Segre embedding
is homologous there to a cycle on a finite union of products of linear planes
of total complex dimension at most k. The flag pair is chosen for the given
chain. The homotopy only has to finish on the prescribed union.
-/

namespace W863SegreCycles

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus W863FlagData
open W863FlagGeometry W863FrameAction W863ProductDeformation W863ProductTransport
open W863SegreSkeleton W863ChainFlags

abbrev variety (n m : ℕ) := W863SegreProduct.image (Full n) (Full m)

/-- The parameter uses standard coordinates after applying the two generic flags. -/
noncomputable def embedding {n m : ℕ} (A : Frames n m) (hA : A ∈ openFrames n m) :
    Board n m ≃ₜ variety n m :=
  (productAction A hA).symm.trans (W863SegreProduct.projectiveHomeomorph
    (⊤ : Submodule ℂ (Coordinates n)) (⊤ : Submodule ℂ (Coordinates m)))

theorem endpoints_carried {n m : ℕ} (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m) :
    ambientImage (embedding A hA) (skeleton n m k) ⊆ imageSkeleton k A hA := by
  rintro M ⟨q, ⟨p, hx, hy⟩, rfl⟩
  let x := (productAction A hA).symm q
  have back : productAction A hA x = q := (productAction A hA).apply_symm_apply q
  have left : (frameAction A.1 hA.1 x.1).val ∈ projectivize (flagPlane p.val.1) := by
    change (productAction A hA x).1.val ∈ _
    rwa [back]
  have right : (frameAction A.2 hA.2 x.2).val ∈ projectivize (flagPlane p.val.2) := by
    change (productAction A hA x).2.val ∈ _
    rwa [back]
  exact mem_image_skeleton A hA x p left right

/-- The full smooth chain lies in the ambient image of the good locus in a
single frame. The local homogeneous representatives can be chosen pointwise. -/
theorem chain_in_good {n m k : ℕ} (c : Chain (2*k) (HSpace (dim n m)))
    (hs : ChainIn (variety n m) c) (smooth : IsSmoothChain c) :
    ∃ A : Frames n m, ∃ hA : A ∈ openFrames n m,
      ChainIn (ambientImage (embedding A hA) (good n m k)) c := by
  obtain ⟨A, hA, generic⟩ := good_flags c hs smooth
  refine ⟨A, hA, ?_⟩
  intro s hcoeff t
  let M : variety n m := ⟨s t, hs s hcoeff t⟩
  let S := W863SegreProduct.projectiveHomeomorph
    (⊤ : Submodule ℂ (Coordinates n)) (⊤ : Submodule ℂ (Coordinates m))
  let x := S.symm M
  obtain ⟨v, w, hv, hw, ev, ew, i, j, sum, hi, hj⟩ := generic s hcoeff t
  have ex : projPt v = x.1.val := ev
  have ey : projPt w = x.2.val := ew
  apply (mem_ambientImage_iff (embedding A hA) (good n m k) M).mpr
  change productAction A hA x ∈ good n m k
  apply (mem_good_iff k (productAction A hA x) (A.1.mulVec v) (A.2.mulVec w)
    (frameAction_repr A.1 hA.1 x.1 v hv ex).symm
    (frameAction_repr A.2 hA.2 x.2 w hw ey).symm).mpr
  exact ⟨⟨(i,j), sum⟩, ⟨i, le_rfl, hi⟩, ⟨j, le_rfl, hj⟩⟩

/-- Unconditional geometric case of the registered Hodge support problem for
the Segre embedding of a product of two full complex projective spaces. -/
theorem smooth_cycle_support (n m k : ℕ) (c : Chain (2*k) (HSpace (dim n m)))
    (hs : ChainIn (variety n m) c) (smooth : IsSmoothChain c) (cyclic : IsCycle c) :
    ∃ Y : Set (HSpace (dim n m)), Y ⊆ variety n m ∧ SmallSupport (dim n m) k Y ∧
      ∃ a : Chain (2*k) (HSpace (dim n m)), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace (dim n m)), ChainIn (variety n m) b ∧
          boundary (2*k) b = c-a := by
  obtain ⟨A, hA, hgood⟩ := chain_in_good c hs smooth
  obtain ⟨a, ha, acyclic, b, hb, eq⟩ :=
    product_representative k (2*k) (embedding A hA) c hgood cyclic
  exact ⟨imageSkeleton k A hA, image_skeleton_subset k A hA, image_skeleton_small k A hA,
    a, fun s h t => endpoints_carried k A hA (ha s h t), acyclic, b, hb, eq⟩

end W863SegreCycles
