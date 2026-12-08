import CountableOrdinalStrips
import HajnalCountableFreeSet

/-! Countable ordinal multiples of initial ordinals above aleph one, including singular initial ordinals. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Countably many columns admit simultaneous independent injections above aleph one. -/
theorem countable_independent_columns_above_aleph_one (κ : Cardinal.{0}) (big : ℵ₁ < κ)
    (I : Type) [Countable I] (G : SimpleGraph (I × κ.ord.ToType))
    (F : I × κ.ord.ToType → Finset (I × κ.ord.ToType))
    (cover : ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y) :
    ∃ f : I → κ.ord.ToType → κ.ord.ToType,
      (∀ i, Function.Injective (f i)) ∧
      ∀ x y : I × κ.ord.ToType, x ≠ y → ¬ G.Adj (x.1, f x.1 x.2) (y.1, f y.1 y.2) := by
  have inf := (Cardinal.aleph0_lt_aleph_one.trans big).le
  apply independent_columns_of_free_projection κ inf I (Cardinal.mk_le_aleph0.trans inf) G F cover
  exact hajnal_free_set_countable κ big (by simp) (projectedNeighbors F) (countable_projectedNeighbors F)

/-- Every countable ordinal multiple of an initial ordinal above aleph one has the registered property. -/
theorem at_initial_times_countable_above_aleph_one (κ : Cardinal.{0}) (big : ℵ₁ < κ)
    (β : Ordinal.{0}) (countable : β.card ≤ ℵ₀) :
    Erdos601.HasPathOrIndepSetOfType.{0} (κ.ord * β) := by
  let L := Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y)
  have value : Ordinal.type L = κ.ord * β := by
    change Ordinal.type (Prod.Lex (fun i j : β.ToType => i < j)
      (fun x y : κ.ord.ToType => x < y)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]
  apply ordinal_of_full_copy L _ value
  intro G noRay
  classical
  let _ : Countable β.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using countable)
  obtain ⟨F, _, cover⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G noRay
  obtain ⟨pick, inj, apart⟩ := countable_independent_columns_above_aleph_one κ big β.ToType G F cover
  exact column_copy_of_independent_levels κ β G pick inj apart

end OrdinalRay

#print axioms OrdinalRay.countable_independent_columns_above_aleph_one
#print axioms OrdinalRay.at_initial_times_countable_above_aleph_one
