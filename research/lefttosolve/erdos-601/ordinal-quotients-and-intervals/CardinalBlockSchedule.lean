import CofinalityEndpoint

/-! # Scheduling small blocks at an infinite cardinal -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

/-- Reorder at most κ many blocks of individual size less than κ so
every proper scheduled prefix has total size less than κ. This also
works at singular κ, where an arbitrary ordering can exhaust κ early. -/
theorem schedule_small_blocks_at_infinite_cardinal {I : Type} {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (indices : #I ≤ κ) (B : I → Type) (small : ∀ i, #(B i) < κ) :
    ∃ key : I → κ.ord.ToType ×ₗ κ.ord.ToType, Function.Injective key ∧
      ∀ i, #(Σ j : {j : I | key j < key i}, B j.val) < κ := by
  classical
  let K := κ.ord.ToType
  let r := fun a b : K => a < b
  have whole : Ordinal.type r = κ.ord := Ordinal.type_toType _
  obtain ⟨code⟩ := (Cardinal.le_def I K).mp (by simpa only [K,Cardinal.mk_toType,Cardinal.card_ord] using indices)
  have mark (i : I) : ∃ z : K, Ordinal.typein r z = (#(B i)).ord :=
    Ordinal.typein_surj r ((Cardinal.ord_lt_ord.mpr (small i)).trans_eq whole.symm)
  choose tag tagSize using mark
  let peak (i : I) := max (code i) (tag i)
  let key (i : I) : K ×ₗ K := toLex (peak i,code i)
  have peak_le {i j : I} (h : key i < key j) : peak i ≤ peak j := by
    have relation : Prod.Lex (· < ·) (· < ·) (peak i,code i) (peak j,code j) := h
    rcases Prod.lex_iff.mp relation with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  refine ⟨key,fun i j eq => code.injective (congrArg (fun k : K ×ₗ K => (ofLex k).2) eq),?_⟩
  intro i
  let J := {j : I | key j < key i}
  have before : #J < κ := by
    have incl : J ⊆ code ⁻¹' Set.Iic (peak i) := fun j h => (le_max_left _ _).trans (peak_le h)
    exact (Cardinal.mk_le_mk_of_subset incl).trans_lt
      ((Cardinal.mk_preimage_of_injective code (Set.Iic (peak i)) code.injective).trans_lt
        (mk_Iic_initial_lt κ inf (peak i)))
  let cap := (Ordinal.typein r (peak i)).card
  have capSmall : cap < κ := Cardinal.lt_ord.mp (Ordinal.typein_lt_self (peak i))
  have bounded (j : J) : #(B j.val) ≤ cap := by
    apply Cardinal.ord_le.mp
    rw [← tagSize j.val]
    exact (Ordinal.typein_le_typein' κ.ord).mpr ((le_max_right _ _).trans (peak_le j.property))
  have ub : (⨆ j : J, #(B j.val)) ≤ cap := ciSup_le' bounded
  exact (Cardinal.mk_sigma _).le.trans_lt ((Cardinal.sum_le_mk_mul_iSup _).trans_lt
    (Cardinal.mul_lt_of_lt inf before (ub.trans_lt capSmall)))

end OrdinalRay

#print axioms OrdinalRay.schedule_small_blocks_at_infinite_cardinal
