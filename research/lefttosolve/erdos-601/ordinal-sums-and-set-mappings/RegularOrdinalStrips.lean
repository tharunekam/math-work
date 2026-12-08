import RegularStrip
import OrdinalCopyTransport

/-! Full order-type independent sets in finitely many blocks of any infinite cardinal. -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph
open scoped Cardinal

theorem cardinal_column_copy (c : Cardinal.{0}) (hc : ℵ₀ ≤ c) (k : ℕ)
    (G : SimpleGraph (Fin k × c.ord.ToType)) (hr : ¬ HasRay G) :
    ∃ S : Set (Fin k × c.ord.ToType), G.IsIndepSet S ∧
      ∃ f : Prod.Lex (fun a b : Fin k => a < b) (fun x y : c.ord.ToType => x < y) ↪r
        Prod.Lex (fun a b : Fin k => a < b) (fun x y : c.ord.ToType => x < y),
        ∀ x, f x ∈ S := by
  classical
  let K := c.ord.ToType
  have hK : #K = c := by simp [K]
  obtain ⟨level, inj, apart⟩ := independent_levels_cardinal k G hr c hc hK.ge
  have fit : #(Fin k × K) ≤ #K := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hK]
    apply Cardinal.mul_le_of_le hc _ le_rfl
    exact (Cardinal.lt_aleph0_of_finite (Fin k)).le.trans hc
  obtain ⟨slot⟩ := (Cardinal.le_def _ _).mp fit
  let pick (x : Fin k × K) : Fin k × K := (x.1, level (slot x))
  let S := Set.range pick
  have independent : G.IsIndepSet S := by
    apply (isIndepSet_iff G).2
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne edge
    exact apart (slot x) (slot y) (fun eq => ne (congrArg pick (slot.injective eq))) x.1 y.1 edge
  let B (i : Fin k) := {x : K | (i,x) ∈ S}
  have copies (i : Fin k) : Nonempty
      ((fun x y : K => x < y) ↪r (fun x y : B i => x < y)) := by
    let build (x : K) : B i := ⟨level (slot (i,x)), ⟨(i,x),rfl⟩⟩
    have buildInj : Function.Injective build := by
      intro x y eq
      exact congrArg Prod.snd (slot.injective (inj (congrArg Subtype.val eq)))
    apply Ordinal.type_le_iff'.mp
    change typeLT c.ord.ToType ≤ typeLT (B i)
    rw [Ordinal.type_toType]
    apply Cardinal.ord_le.mpr
    exact hK.ge.trans (by
      simpa only [Ordinal.card_type] using Cardinal.mk_le_of_injective buildInj)
  let row (i : Fin k) := (copies i).some
  let f (x : Fin k × K) : Fin k × K := (x.1, (row x.1 x.2).val)
  let L := Prod.Lex (fun a b : Fin k => a < b) (fun x y : K => x < y)
  let e : L ↪r L :=
    { toEmbedding :=
        { toFun := f
          inj' := by
            rintro ⟨i,x⟩ ⟨j,y⟩ he
            have eq : i = j := congrArg Prod.fst he
            subst j
            exact Prod.ext rfl ((row i).injective (Subtype.ext (congrArg Prod.snd he))) }
      map_rel_iff' := by
        rintro ⟨i,x⟩ ⟨j,y⟩
        simp only [L, Prod.lex_def]
        change (i < j ∨ i = j ∧ (row i x).val < (row j y).val) ↔ (i < j ∨ i = j ∧ x < y)
        by_cases eq : i = j
        · subst j
          exact or_congr Iff.rfl (and_congr Iff.rfl (row i).map_rel_iff)
        · simp [eq] }
  exact ⟨S, independent, e, fun x => (row x.1 x.2).property⟩

theorem at_infinite_initial_times_nat (c : Cardinal.{0}) (hc : ℵ₀ ≤ c) (k : ℕ) :
    Erdos601.HasPathOrIndepSetOfType.{0} (c.ord * k) := by
  let L := Prod.Lex (fun a b : Fin k => a < b) (fun x y : c.ord.ToType => x < y)
  have value : Ordinal.type L = c.ord * k := by
    change Ordinal.type (Prod.Lex (fun a b : Fin k => a < b) (fun x y : c.ord.ToType => x < y)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_fin]
  exact ordinal_of_full_copy L _ value (cardinal_column_copy c hc k)

theorem regular_column_copy (c : Cardinal.{0}) (hc : c.IsRegular) (k : ℕ)
    (G : SimpleGraph (Fin k × c.ord.ToType)) (hr : ¬ HasRay G) :
    ∃ S : Set (Fin k × c.ord.ToType), G.IsIndepSet S ∧
      ∃ f : Prod.Lex (fun a b : Fin k => a < b) (fun x y : c.ord.ToType => x < y) ↪r
        Prod.Lex (fun a b : Fin k => a < b) (fun x y : c.ord.ToType => x < y),
        ∀ x, f x ∈ S :=
  cardinal_column_copy c hc.aleph0_le k G hr

theorem at_regular_initial_times_nat (c : Cardinal.{0}) (hc : c.IsRegular) (k : ℕ) :
    Erdos601.HasPathOrIndepSetOfType.{0} (c.ord * k) :=
  at_infinite_initial_times_nat c hc.aleph0_le k

end OrdinalRay

#print axioms OrdinalRay.cardinal_column_copy
#print axioms OrdinalRay.at_infinite_initial_times_nat
#print axioms OrdinalRay.regular_column_copy
#print axioms OrdinalRay.at_regular_initial_times_nat
