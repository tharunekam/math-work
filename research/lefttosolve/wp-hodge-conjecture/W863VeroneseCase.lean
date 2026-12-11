import W863VeroneseFull
import W863VeroneseTransport
import W863CoordinateSupport

/-! A prescribed quadratic image of a coordinate plane carries every
ordinary degree-2k class of the quadratic Veronese variety. This is a
registered instance for a nonlinearly embedded projective space. -/

namespace W863VeroneseCase

open OMA.S_wp_hodge_conjecture W863SingularClasses W863SingularInclusion W863HomologyImage
open W863SegreCalculus W863Veronese

abbrev support (n k : ℕ) := plane (W863CoordinateSupport.plane n k)

theorem support_subset (n k : ℕ) : support n k ⊆ variety n :=
  image_mono (W863CoordinateSupport.support_subset n k)

theorem support_small (n k : ℕ) : SmallSupport (dim n n) k (support n k) :=
  smallSupport_plane _ (W863CoordinateSupport.rank_le n k)

theorem all_classes (n k : ℕ) (z : rationalHomology (2*k) (variety n)) :
    z ∈ LinearMap.range (homologyInclusion (2*k) (support_subset n k)).hom :=
  W863SegreHomologySupport.transport (W863CoordinateSupport.support_subset n k)
    (support_subset n k) (fullHomeomorph n)
    ⟨projectiveHomeomorph (W863CoordinateSupport.plane n k), (projectiveHomeomorph (W863CoordinateSupport.plane n k)).continuous⟩
    (fun _ => rfl) (2*k) (W863CoordinateSupport.all_classes n k) z

theorem fixed_support (n k : ℕ) (c : Chain (2*k) (HSpace (dim n n)))
    (hx : ChainIn (variety n) c) (hz : IsCycle c) :
    ∃ u : Chain (2*k) (HSpace (dim n n)), ChainIn (support n k) u ∧ IsCycle u ∧
      ∃ v : Chain (2*k+1) (HSpace (dim n n)), ChainIn (variety n) v ∧ boundary (2*k) v = c-u :=
  (fixed_support_iff (support_subset n k) (2*k) c hx hz).mpr (all_classes n k _)

theorem registered_case (n : ℕ) :
    SmoothProj (dim n n) n (variety n) ∧ ∀ k : ℕ, k ≤ n → W863VeroneseTransport.Degree (variety n) n k := by
  refine ⟨smoothProj_variety n, ?_⟩
  intro k _ c hx _ hz _
  exact ⟨support n k, support_subset n k, support_small n k, fixed_support n k c hx hz⟩

end W863VeroneseCase
