import CountableColumnSelection
import OrdinalCopyTransport
import CanonicalFiniteOrientation

/-! Countable multiples of initial ordinals whose cofinality exceeds aleph one.
The finite orientation is the published reduction of Erdős–Hajnal–Milner, formalized
by @HudZah. The checker imports its unchanged upstream file at the pinned revision. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Transfer rowwise injections with simultaneously independent images to an
order copy of the full lexicographic product. -/
theorem column_copy_of_independent_levels (κ : Cardinal.{0})
    (β : Ordinal.{0})
    (G : SimpleGraph (β.ToType × κ.ord.ToType))
    (pick : β.ToType → κ.ord.ToType → κ.ord.ToType)
    (inj : ∀ i, Function.Injective (pick i))
    (apart : ∀ x y : β.ToType × κ.ord.ToType, x ≠ y →
      ¬ G.Adj (x.1, pick x.1 x.2) (y.1, pick y.1 y.2)) :
    ∃ S : Set (β.ToType × κ.ord.ToType), G.IsIndepSet S ∧
      ∃ e : Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y) ↪r
        Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y),
        ∀ x, e x ∈ S := by
  classical
  let I := β.ToType
  let K := κ.ord.ToType
  let image (x : I × K) : I × K := (x.1, pick x.1 x.2)
  let S := Set.range image
  have independent : G.IsIndepSet S := by
    apply (isIndepSet_iff G).2
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne edge
    exact apart x y (fun eq => ne (congrArg image eq)) edge
  let B (i : I) := {x : K | (i,x) ∈ S}
  have copies (i : I) : Nonempty ((fun x y : K => x < y) ↪r (fun x y : B i => x < y)) := by
    let build (x : K) : B i := ⟨pick i x, ⟨(i,x),rfl⟩⟩
    have buildInj : Function.Injective build := fun _ _ eq => inj i (congrArg Subtype.val eq)
    apply Ordinal.type_le_iff'.mp
    change typeLT κ.ord.ToType ≤ typeLT (B i)
    rw [Ordinal.type_toType]
    apply Cardinal.ord_le.mpr
    have hK : #K = κ := by simp [K]
    exact hK.ge.trans (by
      simpa only [Ordinal.card_type] using Cardinal.mk_le_of_injective buildInj)
  let row (i : I) := (copies i).some
  let f (x : I × K) : I × K := (x.1, (row x.1 x.2).val)
  let L := Prod.Lex (fun i j : I => i < j) (fun x y : K => x < y)
  let e : L ↪r L :=
    { toEmbedding :=
        { toFun := f
          inj' := by
            rintro ⟨i,x⟩ ⟨j,y⟩ h
            have eq : i = j := congrArg Prod.fst h
            subst j
            exact Prod.ext rfl ((row i).injective (Subtype.ext (congrArg Prod.snd h))) }
      map_rel_iff' := by
        rintro ⟨i,x⟩ ⟨j,y⟩
        simp only [L, Prod.lex_def]
        change (i < j ∨ i = j ∧ (row i x).val < (row j y).val) ↔ (i < j ∨ i = j ∧ x < y)
        by_cases eq : i = j
        · subst j
          exact or_congr Iff.rfl (and_congr Iff.rfl (row i).map_rel_iff)
        · simp [eq] }
  exact ⟨S, independent, e, fun x => (row x.1 x.2).property⟩

/-- Cofinality above aleph one supplies independent levels in every countable strip. -/
theorem countable_column_copy (κ : Cardinal.{0}) (cof : ℵ₁ < κ.ord.cof)
    (β : Ordinal.{0}) (countable : β.card ≤ ℵ₀)
    (G : SimpleGraph (β.ToType × κ.ord.ToType)) (noRay : ¬ HasRay G) :
    ∃ S : Set (β.ToType × κ.ord.ToType), G.IsIndepSet S ∧
      ∃ e : Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y) ↪r
        Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y),
        ∀ x, e x ∈ S := by
  classical
  let I := β.ToType
  let _ : Countable β.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using countable)
  obtain ⟨F, _, cover⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G noRay
  obtain ⟨pick, inj, apart⟩ := countable_independent_columns κ cof I G F cover
  exact column_copy_of_independent_levels κ β G pick inj apart

/-- Every countable ordinal multiple κ·β, where κ is initial and has
cofinality greater than aleph one, satisfies the registered partition property. -/
theorem at_initial_times_countable (κ : Cardinal.{0}) (cof : ℵ₁ < κ.ord.cof)
    (β : Ordinal.{0}) (countable : β.card ≤ ℵ₀) :
    Erdos601.HasPathOrIndepSetOfType.{0} (κ.ord * β) := by
  let L := Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y)
  have value : Ordinal.type L = κ.ord * β := by
    change Ordinal.type (Prod.Lex (fun i j : β.ToType => i < j)
      (fun x y : κ.ord.ToType => x < y)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]
  exact ordinal_of_full_copy L _ value (countable_column_copy κ cof β countable)

end OrdinalRay

#print axioms OrdinalRay.countable_column_copy
#print axioms OrdinalRay.at_initial_times_countable

#print axioms OrdinalRay.column_copy_of_independent_levels
