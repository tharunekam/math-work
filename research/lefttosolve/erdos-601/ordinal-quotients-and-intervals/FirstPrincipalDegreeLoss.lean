import TransfiniteDegreePruning
import PrincipalDegreeThresholds

/-! # The first loss of degree under pruning -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph Set
open scoped Cardinal

/-- Every single discarded band has order type strictly below the missing
principal type, even at transfinite stages after full type has been lost. -/
theorem principal_pruning_band_short {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (absent : ω ^ η ∉ independentSpectrum G) {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (below : κ ≤ (ω ^ η).card) (S : Set V) :
    typeLT (S \ cardinalDegreeStep κ G S : Set V) < ω ^ η := by
  classical
  let B := S \ cardinalDegreeStep κ G S
  apply lt_of_le_of_ne ((Ordinal.type_set_le B).trans_eq size)
  intro full
  obtain ⟨x,large⟩ := large_internal_degree_of_positive_remainder reg
    (principal_positive_cardinal_remainder η reg.aleph0_le below) G rayless absent B full
  have sub : G.neighborSet x.val ∩ B ⊆ G.neighborSet x.val ∩ S :=
    fun _ hy => ⟨hy.1,hy.2.1⟩
  have card := (induced_neighbor_intersection_card G B x).le.trans (Cardinal.mk_le_mk_of_subset sub)
  exact x.property.2 ⟨x.property.1,large.trans card⟩

/-- There is a *first* ordinal stage at which an initially full principal
counterexample loses its order type. It must be a nonzero limit strictly
below the successor vertex cardinal, and its earlier layers are all full. -/
theorem first_principal_degree_loss_is_limit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (absent : ω ^ η ∉ independentSpectrum G) {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (below : κ ≤ (ω ^ η).card) :
    ∃ a < (Order.succ #V).ord, Order.IsSuccLimit a ∧
      typeLT (transfiniteDegreeLayer κ G a) < ω ^ η ∧
      ∀ b < a, typeLT (transfiniteDegreeLayer κ G b) = ω ^ η := by
  classical
  let L := transfiniteDegreeLayer κ G
  let B := {a : Ordinal.{0} | typeLT (L a) < ω ^ η}
  obtain ⟨t,ht,empty⟩ := rayless_degree_pruning_exhausts reg.aleph0_le G rayless
  have endpoint : t ∈ B := by
    change typeLT (transfiniteDegreeLayer κ G t) < ω ^ η
    rw [empty]
    simpa using Ordinal.opow_pos η Ordinal.omega0_pos
  obtain ⟨a,small,first⟩ := wellFounded_lt.has_min B ⟨t,endpoint⟩
  change typeLT (L a) < ω ^ η at small
  have earlier (b : Ordinal.{0}) (lt : b < a) : typeLT (L b) = ω ^ η :=
    le_antisymm ((Ordinal.type_set_le (L b)).trans_eq size)
      (le_of_not_gt (fun short => first b short lt))
  refine ⟨a,(le_of_not_gt (first t endpoint)).trans_lt ht,?_,small,earlier⟩
  apply Order.isSuccLimit_iff_of_orderBot.mpr
  constructor
  · intro zero
    have eq : typeLT (L 0) = ω ^ η := by
      rw [show L 0 = Set.univ from transfiniteDegreeLayer_zero κ G]
      exact OMA.Erdos601EHM.typeLT_univ.trans size
    change a = 0 at zero
    exact small.ne (by rw [zero]; exact eq)
  · apply Order.isSuccPrelimit_iff_succ_ne.mpr
    intro b eq
    have lt : b < a := (Order.lt_succ b).trans_eq eq
    have full := cardinalDegreeStep_full reg η
      (principal_positive_cardinal_remainder η reg.aleph0_le below) G rayless absent (L b) (earlier b lt)
    apply small.ne
    rw [← eq]
    change typeLT (transfiniteDegreeLayer κ G (b+1)) = ω ^ η
    rw [transfiniteDegreeLayer_add_one]
    exact full

end OrdinalRay

#print axioms OrdinalRay.principal_pruning_band_short
#print axioms OrdinalRay.first_principal_degree_loss_is_limit
