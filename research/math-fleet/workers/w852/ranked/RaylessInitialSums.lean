import RaylessBlockRectangles
import MixedOrdinalSum
import FiniteOmegaOrdinal

/-! Positive ray-versus-independent-set partition relations at sums of two
arbitrary infinite initial ordinals, including singular cardinals of countable
cofinality. The assembled theorem uses the registered Erdős 601 predicate. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- A full-size subset of an initial ordinal contains an order copy of the
whole initial ordinal, even when the cardinal is singular. -/
theorem initial_order_copy_in_full_set (κ : Cardinal.{0}) (A : Set κ.ord.ToType)
    (size : κ ≤ #A) :
    ∃ e : (fun x y : κ.ord.ToType => x < y) ↪r (fun x y : κ.ord.ToType => x < y),
      ∀ x, e x ∈ A := by
  classical
  have fit : typeLT κ.ord.ToType ≤ typeLT A := by
    rw [Ordinal.type_toType]
    apply Cardinal.ord_le.mpr
    simpa using size
  let f := (Ordinal.type_le_iff'.mp fit).some
  exact ⟨f.trans (Subtype.relEmbedding (fun x y : κ.ord.ToType => x < y) (· ∈ A)),
    fun x => (f x).property⟩

/-- In every graph on κ.ord + ν.ord there is a simple ray or an independent
set of the full ordinal type, for all infinite cardinals κ and ν. -/
theorem at_sum_of_two_infinite_initial_ordinals (κ ν : Cardinal.{0})
    (hk : ℵ₀ ≤ κ) (hn : ℵ₀ ≤ ν) :
    Erdos601.HasPathOrIndepSetOfType (κ.ord + ν.ord) := by
  classical
  by_cases large : ℵ₀ < κ ∨ ℵ₀ < ν
  · let X := κ.ord.ToType
    let Y := ν.ord.ToType
    let lx := fun x y : X => x < y
    let ly := fun x y : Y => x < y
    let r := Sum.Lex lx ly
    have value : Ordinal.type r = κ.ord + ν.ord := by
      change Ordinal.type (Sum.Lex (fun x y : κ.ord.ToType => x < y)
        (fun x y : ν.ord.ToType => x < y)) = _
      rw [Ordinal.type_sum_lex, Ordinal.type_toType, Ordinal.type_toType]
    apply ordinal_of_full_copy r _ value
    intro G noRay
    obtain ⟨A, B, a, b, cross⟩ := rayless_rectangle_for_unequal_or_uncountable_blocks
      (X := X) (Y := Y) G noRay (by simpa [X] using hk) (by simpa [Y] using hn)
      (by simpa [X,Y] using large)
    obtain ⟨left, hleft⟩ := initial_order_copy_in_full_set κ A (by simpa [X] using a)
    obtain ⟨right, hright⟩ := initial_order_copy_in_full_set ν B (by simpa [Y] using b)
    let lp := left.toEmbedding.trans (RelEmbedding.sumLexInl lx ly).toEmbedding
    let rp := right.toEmbedding.trans (RelEmbedding.sumLexInr lx ly).toEmbedding
    obtain ⟨fl, hl⟩ := independent_order_copy_on_injection κ.ord (at_initial_ordinal κ hk) G noRay lp
    obtain ⟨fr, hr⟩ := independent_order_copy_on_injection ν.ord (at_initial_ordinal ν hn) G noRay rp
    let pick := (fl.trans left).sumLexMap (fr.trans right)
    refine ⟨Set.range pick, (isIndepSet_iff G).2 ?_, pick, fun x => ⟨x,rfl⟩⟩
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hl a b (fun eq => ne (congrArg (fun i => pick (Sum.inl i)) eq))
      | inr b => exact cross _ (hleft (fl a)) _ (hright (fr b))
    | inr a =>
      cases b with
      | inl b => exact fun h => cross _ (hleft (fl b)) _ (hright (fr a)) h.symm
      | inr b => exact hr a b (fun eq => ne (congrArg (fun i => pick (Sum.inr i)) eq))
  · have k0 : κ = ℵ₀ := le_antisymm (le_of_not_gt (fun h => large (Or.inl h))) hk
    have n0 : ν = ℵ₀ := le_antisymm (le_of_not_gt (fun h => large (Or.inr h))) hn
    simpa [k0,n0,mul_two] using (at_omega_times_nat 2)

end OrdinalRay

#print axioms OrdinalRay.initial_order_copy_in_full_set
#print axioms OrdinalRay.at_sum_of_two_infinite_initial_ordinals
