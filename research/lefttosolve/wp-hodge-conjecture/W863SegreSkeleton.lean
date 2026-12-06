import W863SegreAntidiagonal
import W863CertifiedSupports
import W863ProductCutoff
import W863FrameAction

/-! A single small projective algebraic support containing the inverse-frame
images of all the allowed flag faces. The finite union is taken inside the
registered Segre ambient space. -/

namespace W863SegreSkeleton

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus W863SegreProduct
open W863ProductCutoff W863FlagGeometry W863FlagData W863FrameAction

theorem smallSupport_mono_parameter {n s k : ℕ} {Y : Set (HSpace n)} (hsk : s ≤ k)
    (h : SmallSupport n s Y) : SmallSupport n k Y := by
  obtain ⟨L, hL⟩ := h.2
  let L' (j : Fin (k + 1)) : Coordinates n := if hj : j.val < s + 1 then L ⟨j.val, hj⟩ else 0
  refine ⟨h.1, L', ?_⟩
  intro z hz hy
  obtain ⟨i, hi⟩ := hL z hz hy
  let j : Fin (k + 1) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hsk)⟩
  have eq : L' j = L i := dif_pos i.isLt
  exact ⟨j, by simpa only [eq] using hi⟩

def family {n m : ℕ} (k : ℕ) (W : Fin (n + 1) → Submodule ℂ (Coordinates n))
    (V : Fin (m + 1) → Submodule ℂ (Coordinates m)) : Set (HSpace (dim n m)) :=
  ⋃ p : Face n m k, image (projectivize (W p.val.1)) (projectivize (V p.val.2))

theorem family_small {n m : ℕ} (k : ℕ) (W : Fin (n + 1) → Submodule ℂ (Coordinates n))
    (V : Fin (m + 1) → Submodule ℂ (Coordinates m))
    (hW : ∀ i, Module.finrank ℂ (W i) ≤ i.val + 1)
    (hV : ∀ j, Module.finrank ℂ (V j) ≤ j.val + 1) :
    SmallSupport (dim n m) k (family k W V) := by
  classical
  let Y (p : Face n m k) := image (projectivize (W p.val.1)) (projectivize (V p.val.2))
  have hY (p : Face n m k) : SmallSupport (dim n m) k (Y p) :=
    smallSupport_mono_parameter p.property
      (W863SegreAvoidance.small_linear_product (W p.val.1) (V p.val.2) (hW _) (hV _))
  simpa [family, Y] using
    (W863CertifiedSupports.smallSupport_finset Finset.univ Y (fun p _ => hY p))

theorem standard_skeleton_small (n m k : ℕ) :
    SmallSupport (dim n m) k (family k (@flagPlane n) (@flagPlane m)) :=
  family_small k _ _ flagPlane_finrank_le flagPlane_finrank_le

/-- The actual finite union in Segre coordinates after undoing two invertible frames. -/
def imageSkeleton {n m : ℕ} (k : ℕ) (A : Frames n m) (h : A ∈ openFrames n m) :
    Set (HSpace (dim n m)) :=
  family k (inverseFlag A.1 h.1) (inverseFlag A.2 h.2)

theorem image_skeleton_small {n m : ℕ} (k : ℕ) (A : Frames n m) (h : A ∈ openFrames n m) :
    SmallSupport (dim n m) k (imageSkeleton k A h) :=
  family_small k _ _ (fun i => (finrank_inverseFlag A.1 h.1 i).le)
    (fun j => (finrank_inverseFlag A.2 h.2 j).le)

private theorem projectivize_subset_full {n : ℕ} (W : Submodule ℂ (Coordinates n)) :
    projectivize W ⊆ Full n := by
  rintro x ⟨z, _, hz, hx⟩
  exact ⟨z, by trivial, hz, hx⟩

theorem image_skeleton_subset {n m : ℕ} (k : ℕ) (A : Frames n m) (h : A ∈ openFrames n m) :
    imageSkeleton k A h ⊆ image (Full n) (Full m) := by
  intro x hx
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
  exact image_mono (projectivize_subset_full _) (projectivize_subset_full _) hp

/-- Membership in a standard allowed face after applying a frame certifies
membership of the original tensor in the inverse-frame support. -/
theorem mem_image_skeleton {n m k : ℕ} (A : Frames n m) (h : A ∈ openFrames n m)
    (x : Full n × Full m) (p : Face n m k)
    (hx : (frameAction A.1 h.1 x.1).val ∈ projectivize (flagPlane p.val.1))
    (hy : (frameAction A.2 h.2 x.2).val ∈ projectivize (flagPlane p.val.2)) :
    matrixTensor x.1.val x.2.val ∈ imageSkeleton k A h :=
  Set.mem_iUnion.mpr ⟨p, x.1.val, (mem_inverseFlag_projectivize _ _ _ _).mpr hx,
    x.2.val, (mem_inverseFlag_projectivize _ _ _ _).mpr hy, rfl⟩

/-- The explicit linear-section description gives the same union of inverse-frame faces. -/
theorem locus_eq_imageSkeleton {n m : ℕ} (k : ℕ) (A : Frames n m) (h : A ∈ openFrames n m) :
    W863SegreAntidiagonal.locus k A = imageSkeleton k A h :=
  W863SegreAntidiagonal.locus_eq_faces k A h

end W863SegreSkeleton
