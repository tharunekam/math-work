import PolarizedFiniteMaps
import CofiniteOrdinalCopy
import InitialOrdinal
import OrdinalCopyTransport
import CanonicalFiniteOrientation

/-! Prepending a sufficiently large initial ordinal preserves the registered partition
property of a limit ordinal. The finite orientation is the upstream construction. -/

namespace OrdinalRay

open Set Cardinal Ordinal Order SimpleGraph
open scoped Cardinal

/-- Pull a ray-free graph back along an injection. A positive ordinal supplies a
full order copy in the parameter space whose image is independent in the graph. -/
theorem independent_order_copy_on_injection (α : Ordinal.{0})
    (good : Erdos601.HasPathOrIndepSetOfType α) {V : Type} (G : SimpleGraph V)
    (noRay : ¬ HasRay G) (put : α.ToType ↪ V) :
    ∃ f : (fun x y : α.ToType => x < y) ↪r (fun x y : α.ToType => x < y),
      ∀ x y, x ≠ y → ¬ G.Adj (put (f x)) (put (f y)) := by
  classical
  rcases good (G.comap put) with ⟨g, inj, path⟩ | ⟨S, independent, value⟩
  · exact (noRay ⟨fun n => put (g n), put.injective.comp inj, path⟩).elim
  · let q := (Ordinal.type_eq.mp ((Ordinal.type_toType α).trans value.symm)).some
    let f := q.toRelEmbedding.trans (Subtype.relEmbedding (fun x y : α.ToType => x < y) (· ∈ S))
    refine ⟨f, ?_⟩
    intro x y ne
    exact (isIndepSet_iff _).mp independent (q x).property (q y).property
      (fun h => ne (f.injective h))

/-- If α is a positive limit ordinal and its cardinality is smaller than the
cofinality of the initial ordinal κ, then κ + α is also positive. -/
theorem at_initial_add_smaller_limit (κ : Cardinal.{0}) (α : Ordinal.{0})
    (limit : IsSuccLimit α) (gap : α.card < κ.ord.cof)
    (good : Erdos601.HasPathOrIndepSetOfType α) :
    Erdos601.HasPathOrIndepSetOfType (κ.ord + α) := by
  classical
  let X := κ.ord.ToType
  let Y := α.ToType
  let lx := fun x y : X => x < y
  let ly := fun x y : Y => x < y
  let r := Sum.Lex lx ly
  have value : Ordinal.type r = κ.ord + α := by
    change Ordinal.type (Sum.Lex (fun x y : κ.ord.ToType => x < y) (fun x y : α.ToType => x < y)) = _
    rw [Ordinal.type_sum_lex, Ordinal.type_toType, Ordinal.type_toType]
  apply ordinal_of_full_copy r _ value
  intro G noRay
  have tailInf := Ordinal.aleph0_le_card.mpr (Ordinal.omega0_le_of_isSuccLimit limit)
  have initialInf : ℵ₀ ≤ κ := tailInf.trans (gap.le.trans (Cardinal.cof_ord_le _))
  obtain ⟨F, _, cover⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G noRay
  obtain ⟨A, t, size, cross⟩ := cofinite_right_of_finite_orientation
    (X := X) (Y := Y) (by simpa [Y] using tailInf) (by simpa [X, Y] using gap)
    (fun x y => G.Adj (Sum.inl x) (Sum.inr y)) F (fun x y => cover (Sum.inl x) (Sum.inr y))
  have leftFits : Ordinal.type lx ≤ typeLT A := by
    change typeLT κ.ord.ToType ≤ typeLT A
    rw [Ordinal.type_toType]
    apply Cardinal.ord_le.mpr
    simpa [X] using size
  let smallLeft := (Ordinal.type_le_iff'.mp leftFits).some
  let left := smallLeft.trans (Subtype.relEmbedding lx (· ∈ A))
  have inLeft (x : X) : left x ∈ A := (smallLeft x).property
  obtain ⟨right, inRight⟩ := avoid_finset_at_limit α limit t
  let lp := left.toEmbedding.trans (RelEmbedding.sumLexInl lx ly).toEmbedding
  let rp := right.toEmbedding.trans (RelEmbedding.sumLexInr lx ly).toEmbedding
  obtain ⟨fl, hl⟩ := independent_order_copy_on_injection κ.ord
    (at_initial_ordinal κ initialInf) G noRay lp
  obtain ⟨fr, hr⟩ := independent_order_copy_on_injection α good G noRay rp
  let pick := (fl.trans left).sumLexMap (fr.trans right)
  refine ⟨Set.range pick, (isIndepSet_iff G).2 ?_, pick, fun x => ⟨x,rfl⟩⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hl a b (fun eq => ne (congrArg (fun i => pick (Sum.inl i)) eq))
    | inr b => exact cross _ (inLeft (fl a)) _ (inRight (fr b))
  | inr a =>
    cases b with
    | inl b => exact fun h => cross _ (inLeft (fl b)) _ (inRight (fr a)) h.symm
    | inr b => exact hr a b (fun eq => ne (congrArg (fun i => pick (Sum.inr i)) eq))

end OrdinalRay

#print axioms OrdinalRay.independent_order_copy_on_injection
#print axioms OrdinalRay.at_initial_add_smaller_limit
