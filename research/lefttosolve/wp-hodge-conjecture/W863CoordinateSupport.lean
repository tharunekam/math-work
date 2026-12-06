import W863SegreHomologySupport
import W863ProjectionMotion

/-! The first projection of a Segre variety sends its prescribed degree-2k
skeleton into a single coordinate projective plane. The diagonal section
then gives a representative on that plane for every ordinary class. -/

namespace W863CoordinateSupport

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagGeometry W863SegreCalculus
open W863SingularClasses W863SingularInclusion W863HomologyImage

def index (n k : ℕ) : Fin (n+1) := ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

abbrev plane (n k : ℕ) := flagPlane (index n k)

abbrev support (n k : ℕ) := projectivize (plane n k)

theorem support_subset (n k : ℕ) : support n k ⊆ Full n :=
  W863ProjectionMotion.projectivize_mono le_top

theorem rank_le (n k : ℕ) : Module.finrank ℂ (plane n k) ≤ k+1 :=
  (flagPlane_finrank_le (index n k)).trans (Nat.succ_le_succ (Nat.min_le_left _ _))

theorem first_on_support {n k : ℕ}
    {M : HSpace (dim n n)} (hM : M ∈ W863StandardSegre.support n n k) :
    leftTrace n n M ∈ support n k := by
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hM
  obtain ⟨x, hx, y, hy, rfl⟩ := hp
  rw [leftTrace_matrixTensor x y (trace_projectivize _ ⟨y, hy⟩)]
  have hi : p.val.1 ≤ index n k := by
    change p.val.1.val ≤ min k n
    exact le_min (le_trans (Nat.le_add_right _ _) p.property) (Nat.le_of_lt_succ p.val.1.isLt)
  have inc : flagPlane p.val.1 ≤ plane n k := by
    intro z hz j hj
    exact (mem_flagPlane _ _).mp hz j (lt_of_le_of_lt hi hj)
  exact W863ProjectionMotion.projectivize_mono inc hx

theorem all_classes (n k : ℕ) (z : rationalHomology (2*k) (Full n)) :
    z ∈ LinearMap.range (homologyInclusion (2*k) (support_subset n k)).hom := by
  let e := W863StandardSegre.segre n n
  let p : C(W863SegreCycles.variety n n, Full n) :=
    ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  let s : C(Full n, W863SegreCycles.variety n n) :=
    ⟨fun x => e (x,x), e.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have split (x : Full n) : p (s x) = x :=
    congrArg Prod.fst (e.symm_apply_apply (x,x))
  let r : C(W863StandardSegre.support n n k, support n k) :=
    ⟨fun x => ⟨leftTrace n n x.val, first_on_support x.property⟩,
      (W863SegreProduct.continuous_leftTrace.comp continuous_subtype_val).subtype_mk _⟩
  exact W863SegreHomologySupport.transport_retract (W863StandardSegre.support_subset n n k)
    (support_subset n k) p s split r (fun _ => rfl) (2*k)
    (W863SegreHomologySupport.standard_range n n k) z

theorem fixed_support (n k : ℕ) (c : Chain (2*k) (HSpace n))
    (hx : ChainIn (Full n) c) (hz : IsCycle c) :
    ∃ u : Chain (2*k) (HSpace n), ChainIn (support n k) u ∧ IsCycle u ∧
      ∃ v : Chain (2*k+1) (HSpace n), ChainIn (Full n) v ∧ boundary (2*k) v = c-u :=
  (fixed_support_iff (support_subset n k) (2*k) c hx hz).mpr (all_classes n k _)

end W863CoordinateSupport
