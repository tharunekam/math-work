import FinitelyEnumeratedColoring
import HomogeneousOrdinalProducts
import OrdinalCopyTransport
import CanonicalFiniteOrientation

/-! Graph partition relations at finite products of initial ordinals with uncountable cofinality. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- The upstream finite orientation supplies a countable proper coloring of
every ray-free graph on a well-order, including graphs of arbitrarily large size. -/
theorem rayless_countable_coloring {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (noRay : ¬ HasRay G) :
    ∃ color : V → ℕ × List ℕ, ∀ x y, x ≠ y → G.Adj x y → color x ≠ color y := by
  classical
  obtain ⟨F, _, cover⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G noRay
  have minimum (P : V → Prop) (existsPoint : ∃ x, P x) :
      ∃ x, P x ∧ ∀ y, P y → ¬ y < x := wellFounded_lt.has_min {x | P x} existsPoint
  obtain ⟨f, proper⟩ := color_finitely_enumerated_map (fun x y : V => x < y)
    wellFounded_lt lt_trichotomy minimum (fun x => (F x).toList)
  refine ⟨f, ?_⟩
  intro x y ne edge eq
  rcases cover x y edge with right | left
  · exact proper x y ne (Finset.mem_toList.mpr right) eq
  · exact proper y x ne.symm (Finset.mem_toList.mpr left) eq.symm

/-- Point colorings suffice whenever all countable point colorings admit a full
monochromatic order copy. -/
theorem at_of_homogeneous_points (α : Ordinal.{0})
    (homogeneous : HomogeneousOrderCopies (ℕ × List ℕ) (fun x y : α.ToType => x < y)) :
    Erdos601.HasPathOrIndepSetOfType α := by
  apply ordinal_of_full_copy (fun x y : α.ToType => x < y) α (Ordinal.type_toType α)
  intro G noRay
  obtain ⟨color, proper⟩ := rayless_countable_coloring G noRay
  obtain ⟨c, e, constant⟩ := homogeneous color
  refine ⟨Set.range e, (isIndepSet_iff G).2 ?_, e, fun x => ⟨x,rfl⟩⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne edge
  exact proper _ _ ne edge ((constant x).trans (constant y).symm)

/-- Any ordered pair of initial ordinals of uncountable cofinality gives a
positive ordinal product, independently of the relative sizes of the factors. -/
theorem at_product_of_uncountable_cofinalities (κ ν : Cardinal.{0})
    (hk : ℵ₀ < κ.ord.cof) (hl : ℵ₀ < ν.ord.cof) :
    Erdos601.HasPathOrIndepSetOfType (κ.ord * ν.ord) := by
  have colors : #(ℕ × List ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  apply at_of_homogeneous_points
  exact homogeneous_ordinal_mul _ _
    (homogeneous_initial_ordinal _ κ (hk.le.trans (Ordinal.cof_ord_le _)) (colors.trans_lt hk))
    (homogeneous_initial_ordinal _ ν (hl.le.trans (Ordinal.cof_ord_le _)) (colors.trans_lt hl))

/-- Every nonzero finite power of an initial ordinal of uncountable cofinality
has the registered graph property. -/
theorem at_finite_power_of_uncountable_cofinality (κ : Cardinal.{0})
    (hk : ℵ₀ < κ.ord.cof) (n : ℕ) :
    Erdos601.HasPathOrIndepSetOfType (κ.ord ^ (n+1)) := by
  have colors : #(ℕ × List ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have base := homogeneous_initial_ordinal (ℕ × List ℕ) κ
    (hk.le.trans (Ordinal.cof_ord_le _)) (colors.trans_lt hk)
  apply at_of_homogeneous_points
  induction n with
  | zero =>
    change HomogeneousOrderCopies (ℕ × List ℕ) (fun x y : (κ.ord ^ (1 : ℕ)).ToType => x < y)
    rw [pow_one]
    exact base
  | succ n ih =>
    rw [pow_succ]
    exact homogeneous_ordinal_mul _ _ ih base

/-- A nonempty finite product can mix initial ordinals of different sizes in
any order, provided that each cardinal has uncountable cofinality. -/
theorem at_finite_product_of_uncountable_cofinalities
    (κ : Cardinal.{0}) (hκ : ℵ₀ < κ.ord.cof)
    (factors : List Cardinal.{0}) (large : ∀ ν ∈ factors, ℵ₀ < ν.ord.cof) :
    Erdos601.HasPathOrIndepSetOfType
      (factors.foldr (fun ν acc => ν.ord * acc) κ.ord) := by
  have colors : #(ℕ × List ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have each (ν : Cardinal.{0}) (h : ℵ₀ < ν.ord.cof) :=
    homogeneous_initial_ordinal (ℕ × List ℕ) ν
      (h.le.trans (Ordinal.cof_ord_le _)) (colors.trans_lt h)
  apply at_of_homogeneous_points
  induction factors with
  | nil => exact each κ hκ
  | cons ν rest ih =>
    apply homogeneous_ordinal_mul
    · exact each ν (large ν (List.mem_cons_self ..))
    · exact ih (fun a ha => large a (List.mem_cons_of_mem _ ha))

end OrdinalRay

#print axioms OrdinalRay.rayless_countable_coloring
#print axioms OrdinalRay.at_of_homogeneous_points
#print axioms OrdinalRay.at_product_of_uncountable_cofinalities
#print axioms OrdinalRay.at_finite_power_of_uncountable_cofinality

#print axioms OrdinalRay.at_finite_product_of_uncountable_cofinalities
