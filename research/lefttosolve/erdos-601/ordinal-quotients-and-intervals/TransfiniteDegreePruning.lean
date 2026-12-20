import RaylessFiniteDegree
import RegularCardinalDegreeCore
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-! # Transfinite pruning by internal degree -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- The monotone operation which removes all vertices of internal degree below κ. -/
def cardinalDegreeOrderHom {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) : Set V →o Set V where
  toFun := cardinalDegreeStep κ G
  monotone' := by
    intro S T sub v hv
    exact ⟨sub hv.1,hv.2.trans (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right _ sub))⟩

/-- The common transfinite continuation of the finite degree layers. -/
def transfiniteDegreeLayer {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) (a : Ordinal.{0}) : Set V :=
  OrdinalApprox.gfpApprox (cardinalDegreeOrderHom κ G) ⊤ a

theorem transfiniteDegreeLayer_zero {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) :
    transfiniteDegreeLayer κ G 0 = Set.univ :=
  OrdinalApprox.gfpApprox_zero _

theorem transfiniteDegreeLayer_add_one {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V)
    (a : Ordinal.{0}) :
    transfiniteDegreeLayer κ G (a+1) = cardinalDegreeStep κ G (transfiniteDegreeLayer κ G a) :=
  OrdinalApprox.gfpApprox_add_one _ le_top a

theorem transfiniteDegreeLayer_antitone {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) :
    Antitone (transfiniteDegreeLayer κ G) :=
  OrdinalApprox.gfpApprox_anti_right _

theorem transfiniteDegreeLayer_limit {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V)
    {a : Ordinal.{0}} (lim : Order.IsSuccLimit a) :
    transfiniteDegreeLayer κ G a = ⋂ b : Set.Iio a, transfiniteDegreeLayer κ G b :=
  OrdinalApprox.gfpApprox_of_isSuccLimit _ lim

/-- Every nonempty layer loses at least one vertex at the next step. -/
theorem rayless_degree_step_removes_vertex {V : Type} {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (S : Set V) (ne : S.Nonempty) :
    ∃ x ∈ S, x ∉ cardinalDegreeStep κ G S := by
  obtain ⟨x,hx,finite⟩ := finite_internal_degree_of_rayless G rayless S ne
  exact ⟨x,hx,fun kept => (Cardinal.lt_aleph0_iff_set_finite.mpr finite).not_ge (inf.trans kept.2)⟩

/-- On any rayless graph the degree pruning is already empty strictly
before the first ordinal of the successor of the vertex cardinality.
Use distinct removed vertices, so the bound involves V itself. -/
theorem rayless_degree_pruning_exhausts {V : Type} {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ a < (Order.succ #V).ord, transfiniteDegreeLayer κ G a = ∅ := by
  classical
  let K := (Order.succ #V).ord
  let L := transfiniteDegreeLayer κ G
  have mono : Antitone L := transfiniteDegreeLayer_antitone κ G
  by_contra bad
  have gone (a : Ordinal.{0}) (ha : a < K) : ∃ x ∈ L a, x ∉ L (a+1) := by
    obtain ⟨x,hx,drop⟩ := rayless_degree_step_removes_vertex inf G rayless (L a)
      (Set.nonempty_iff_ne_empty.mpr (fun eq => bad ⟨a,ha,eq⟩))
    exact ⟨x,hx,by simpa only [L,transfiniteDegreeLayer_add_one] using drop⟩
  have pos : 0 < K := by
    change 0 < (Order.succ #V).ord
    rw [← Cardinal.ord_zero,Cardinal.ord_lt_ord]
    exact (show (0 : Cardinal) ≤ #V from bot_le).trans_lt (Order.lt_succ #V)
  let g (a : Ordinal.{0}) : V := if ha : a < K then (gone a ha).choose else (gone 0 pos).choose
  have spec {a : Ordinal.{0}} (ha : a < K) : g a ∈ L a ∧ g a ∉ L (a+1) := by
    simpa [g,ha] using (gone a ha).choose_spec
  have distinct {a b : Ordinal.{0}} (lt : a < b) (hb : b < K) : g a ≠ g b := by
    intro eq
    apply (spec (lt.trans hb)).2
    rw [eq]
    exact mono (Order.succ_le_of_lt lt) (spec hb).1
  apply Cardinal.not_injective_limitation_set g
  intro a ha b hb eq
  exact le_antisymm (le_of_not_gt (fun lt => distinct lt ha eq.symm))
    (le_of_not_gt (fun lt => distinct lt hb eq))

end OrdinalRay

#print axioms OrdinalRay.cardinalDegreeOrderHom
#print axioms OrdinalRay.transfiniteDegreeLayer_zero
#print axioms OrdinalRay.transfiniteDegreeLayer_add_one
#print axioms OrdinalRay.transfiniteDegreeLayer_antitone
#print axioms OrdinalRay.transfiniteDegreeLayer_limit
#print axioms OrdinalRay.rayless_degree_step_removes_vertex
#print axioms OrdinalRay.rayless_degree_pruning_exhausts
