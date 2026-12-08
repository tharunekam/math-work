import CanonicalEHM
import Ray

/-! Order types realized by independent subsets and their downward closure. -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph Set

/-- The order types realized by independent subsets of a well-ordered graph. -/
def independentSpectrum {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) : Set Ordinal.{0} :=
  {β | ∃ S : Set V, G.IsIndepSet S ∧ typeLT S = β}

/-- Every smaller type is realized inside a specified independent subset. -/
theorem independent_subset_of_smaller_type {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) {S : Set V} (indep : G.IsIndepSet S) {β : Ordinal.{0}}
    (le : β ≤ typeLT S) : ∃ T ⊆ S, G.IsIndepSet T ∧ typeLT T = β := by
  have emb : Nonempty ((fun x y : β.ToType => x < y) ↪r (fun x y : S => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using le
  obtain ⟨e⟩ := emb
  let f : β.ToType → V := fun x => (e x).val
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  have inside : f '' (Set.univ : Set β.ToType) ⊆ S := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).property
  refine ⟨_, inside, ?_, ?_⟩
  · exact (isIndepSet_iff G).mpr fun _ hx _ hy ne => (isIndepSet_iff G).mp indep (inside hx) (inside hy) ne
  · rw [OMA.Erdos601EHM.typeLT_image_strictMono mono, OMA.Erdos601EHM.typeLT_univ,
      Ordinal.type_toType]

/-- The spectrum of any graph is downward closed, irrespective of rays. -/
theorem independentSpectrum_lower {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) : IsLowerSet (independentSpectrum G) := by
  rintro β γ le ⟨S, indep, rfl⟩
  obtain ⟨T, _, free, eq⟩ := independent_subset_of_smaller_type G indep le
  exact ⟨T, free, eq⟩

/-- A rayless graph on any well-order realizes every positive ordinal
bounded by its order type. Restrict the graph to a copy of that ordinal. -/
theorem positive_mem_independentSpectrum {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {β : Ordinal.{0}}
    (le : β ≤ typeLT V) (good : HasPathOrIndepSetOfType β) : β ∈ independentSpectrum G := by
  have emb : Nonempty ((fun x y : β.ToType => x < y) ↪r (fun x y : V => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using le
  obtain ⟨e⟩ := emb
  have mono : StrictMono (fun x => e x) := fun _ _ h => e.map_rel_iff.mpr h
  rcases good (G.comap e) with ⟨f, finj, edges⟩ | ⟨S, free, eq⟩
  · exact (rayless ⟨fun n => e (f n), e.injective.comp finj, edges⟩).elim
  · refine ⟨e '' S, ?_, (OMA.Erdos601EHM.typeLT_image_strictMono mono S).trans eq⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne edge
    exact free hx hy (fun eq => ne (congrArg e eq)) edge

/-- If positive types are cofinal below κ, every rayless graph on a
well-order of type at least κ realizes all ordinals strictly below κ. -/
theorem Iio_subset_independentSpectrum_of_cofinal {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {κ : Ordinal.{0}} (bound : κ ≤ typeLT V)
    (cofinal : ∀ β < κ, ∃ γ, β ≤ γ ∧ γ ≤ κ ∧ HasPathOrIndepSetOfType γ) :
    Set.Iio κ ⊆ independentSpectrum G := by
  intro β hβ
  obtain ⟨γ, le, upper, good⟩ := cofinal β hβ
  exact independentSpectrum_lower G le (positive_mem_independentSpectrum G rayless (upper.trans bound) good)

/-- Below the EHM boundary one can move to a strictly larger limit ordinal
by adding ω and still remain below the boundary. -/
theorem add_omega_lt_ehm_boundary {β : Ordinal.{0}} (small : β < (ω_ 1) ^ (ω + 2)) :
    β + ω < (ω_ 1) ^ (ω + 2) := by
  have base : Ordinal.IsPrincipal (· + ·) (ω_ 1 : Ordinal.{0}) := by
    simpa using Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph (1 : Ordinal.{0}))
  have exp : (1 : Ordinal.{0}) ≤ ω + 2 := Ordinal.one_lt_omega0.le.trans le_self_add
  have big : (ω : Ordinal.{0}) < (ω_ 1) ^ (ω + 2) := by
    exact Ordinal.omega0_lt_omega_one.trans_le (by
      simpa using Ordinal.opow_le_opow_right (Ordinal.omega_pos 1) exp)
  exact (Ordinal.isPrincipal_add_opow_of_isPrincipal_add base (ω + 2)) small big

/-- Every rayless graph on or beyond the EHM boundary realizes *every*
smaller order type, including the nontrivial successors. -/
theorem below_ehm_boundary_subset_independentSpectrum {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (bound : (ω_ 1) ^ (ω + 2) ≤ typeLT V) :
    Set.Iio ((ω_ 1) ^ (ω + 2)) ⊆ independentSpectrum G := by
  apply Iio_subset_independentSpectrum_of_cofinal G rayless bound
  intro β small
  have room := add_omega_lt_ehm_boundary small
  exact ⟨β + ω, le_self_add, room.le,
    OMA.Erdos601EHM.erdos_hajnal_milner_1970_proof _ (Ordinal.isSuccLimit_add_iff.mpr
      (Or.inl Ordinal.isSuccLimit_omega0)) room⟩

/-- On the boundary the only possible omission of a rayless graph is
the top order type itself. The spectrum is either closed or open there. -/
theorem independentSpectrum_ehm_boundary {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (size : typeLT V = (ω_ 1) ^ (ω + 2)) :
    independentSpectrum G = Set.Iic ((ω_ 1) ^ (ω + 2)) ∨
    independentSpectrum G = Set.Iio ((ω_ 1) ^ (ω + 2)) := by
  have upper : independentSpectrum G ⊆ Set.Iic ((ω_ 1) ^ (ω + 2)) := by
    rintro _ ⟨S, _, rfl⟩
    exact (Ordinal.type_set_le S).trans_eq size
  classical
  by_cases top : (ω_ 1) ^ (ω + 2) ∈ independentSpectrum G
  · exact Or.inl (Set.Subset.antisymm upper (fun _ le => independentSpectrum_lower G le top))
  · apply Or.inr
    apply Set.Subset.antisymm _ (below_ehm_boundary_subset_independentSpectrum G rayless size.ge)
    intro β mem
    change β < (ω_ 1) ^ (ω + 2)
    exact lt_of_le_of_ne (show β ≤ (ω_ 1) ^ (ω + 2) from upper mem) (fun eq => top (eq ▸ mem))

/-- At the EHM boundary a negative partition instance is equivalent to a
rayless graph whose independent subsets realize exactly the proper types. -/
theorem not_ehm_iff_exists_open_spectrum :
    ¬ HasPathOrIndepSetOfType.{0} ((ω_ 1) ^ (ω + 2)) ↔
    ∃ G : SimpleGraph (((ω_ 1 : Ordinal.{0}) ^ (ω + 2)).ToType),
      ¬ HasRay G ∧ independentSpectrum G = Set.Iio ((ω_ 1) ^ (ω + 2)) := by
  classical
  constructor
  · intro bad
    by_contra none
    apply bad
    intro G
    by_cases ray : HasRay G
    · exact Or.inl ray
    · right
      rcases independentSpectrum_ehm_boundary G ray (Ordinal.type_toType _) with full | missing
      · change (ω_ 1) ^ (ω + 2) ∈ independentSpectrum G
        rw [full]
        exact Set.mem_Iic.mpr le_rfl
      · exact (none ⟨G, ray, missing⟩).elim
  · rintro ⟨G, rayless, missing⟩ good
    rcases good G with ray | full
    · exact rayless ray
    · change (ω_ 1) ^ (ω + 2) ∈ independentSpectrum G at full
      rw [missing] at full
      exact (lt_irrefl _ (Set.mem_Iio.mp full))

/-- Every rayless graph on the boundary has the boundary as the least
upper bound of its independent order types, whether or not it is attained. -/
theorem isLUB_independentSpectrum_ehm {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (size : typeLT V = (ω_ 1) ^ (ω + 2)) :
    IsLUB (independentSpectrum G) ((ω_ 1) ^ (ω + 2)) := by
  constructor
  · rintro β ⟨S, _, rfl⟩
    exact (Ordinal.type_set_le S).trans_eq size
  · intro β upper
    apply le_of_not_gt
    intro small
    have mem : β + ω ∈ independentSpectrum G :=
      below_ehm_boundary_subset_independentSpectrum G rayless size.ge (add_omega_lt_ehm_boundary small)
    exact (lt_add_of_pos_right β Ordinal.omega0_pos).not_ge (upper mem)

end OrdinalRay

#print axioms OrdinalRay.independentSpectrum
#print axioms OrdinalRay.independent_subset_of_smaller_type
#print axioms OrdinalRay.independentSpectrum_lower
#print axioms OrdinalRay.positive_mem_independentSpectrum
#print axioms OrdinalRay.Iio_subset_independentSpectrum_of_cofinal
#print axioms OrdinalRay.below_ehm_boundary_subset_independentSpectrum
#print axioms OrdinalRay.independentSpectrum_ehm_boundary

#print axioms OrdinalRay.add_omega_lt_ehm_boundary
#print axioms OrdinalRay.not_ehm_iff_exists_open_spectrum
#print axioms OrdinalRay.isLUB_independentSpectrum_ehm
