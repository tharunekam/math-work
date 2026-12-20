import BoundedMapFreeSet
import CountableOrdinalStrips

/-! The registered ordinal partition relation for products with an arbitrary
number of blocks below the cofinality threshold of the initial block. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Projecting finitely many outgoing edges per vertex across at most μ rows
produces a μ-bounded set of bad levels, for every infinite μ. -/
theorem mk_projectedNeighbors_le {I K : Type} (μ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ)
    (width : #I ≤ μ) (F : I × K → Finset (I × K)) (x : K) : #(projectedNeighbors F x) ≤ μ := by
  let row (i : I) := Prod.snd '' (↑(F (i,x)) : Set (I × K))
  have finiteRow (i : I) : #(row i) ≤ μ := by
    have h : (row i).Countable := (F (i,x)).finite_toSet.countable.image Prod.snd
    let _ : Countable (row i) := h.to_subtype
    exact Cardinal.mk_le_aleph0.trans infinite
  change #(⋃ i, row i) ≤ μ
  exact (Cardinal.mk_iUnion_le row).trans
    (Cardinal.mul_le_of_le infinite width (ciSup_le' finiteRow))

/-- Arbitrarily many columns below the indicated cofinality threshold admit
simultaneously independent injections, one for each column. -/
theorem independent_columns_below_cofinality (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ)
    (cof : Order.succ μ < κ.ord.cof) (I : Type) (width : #I ≤ μ)
    (G : SimpleGraph (I × κ.ord.ToType))
    (F : I × κ.ord.ToType → Finset (I × κ.ord.ToType))
    (cover : ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y) :
    ∃ f : I → κ.ord.ToType → κ.ord.ToType, (∀ i, Function.Injective (f i)) ∧
      ∀ x y : I × κ.ord.ToType, x ≠ y → ¬ G.Adj (x.1, f x.1 x.2) (y.1, f y.1 y.2) := by
  have le : μ ≤ κ := (Order.le_succ μ).trans (cof.le.trans (Ordinal.cof_ord_le κ))
  apply independent_columns_of_free_projection κ (infinite.trans le) I (width.trans le) G F cover
  exact free_set_of_bounded_map μ κ infinite (by simp) cof (projectedNeighbors F)
    (mk_projectedNeighbors_le μ infinite width F)

/-- A simultaneous independent selection after every finite orientation gives the
registered ordinal partition property at the corresponding product. -/
theorem at_initial_times_of_columns (κ : Cardinal.{0}) (β : Ordinal.{0})
    (select : ∀ (G : SimpleGraph (β.ToType × κ.ord.ToType))
      (F : β.ToType × κ.ord.ToType → Finset (β.ToType × κ.ord.ToType)),
      (∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y) →
      ∃ f : β.ToType → κ.ord.ToType → κ.ord.ToType, (∀ i, Function.Injective (f i)) ∧
        ∀ x y : β.ToType × κ.ord.ToType, x ≠ y → ¬ G.Adj (x.1, f x.1 x.2) (y.1, f y.1 y.2)) :
    Erdos601.HasPathOrIndepSetOfType.{0} (κ.ord * β) := by
  let L := Prod.Lex (fun i j : β.ToType => i < j) (fun x y : κ.ord.ToType => x < y)
  have value : Ordinal.type L = κ.ord * β := by
    change Ordinal.type (Prod.Lex (fun i j : β.ToType => i < j)
      (fun x y : κ.ord.ToType => x < y)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]
  apply ordinal_of_full_copy L _ value
  intro G noRay
  classical
  obtain ⟨F, _, cover⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G noRay
  obtain ⟨pick, inj, apart⟩ := select G F cover
  exact column_copy_of_independent_levels κ β G pick inj apart

/-- The multiplier may be any ordinal of cardinality at most μ, with no
countability assumption, when the cofinality of κ is above the successor of μ. -/
theorem at_initial_times_below_cofinality (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ)
    (cof : Order.succ μ < κ.ord.cof) (β : Ordinal.{0}) (width : β.card ≤ μ) :
    Erdos601.HasPathOrIndepSetOfType.{0} (κ.ord * β) :=
  at_initial_times_of_columns κ β
    (independent_columns_below_cofinality μ κ infinite cof β.ToType (by simpa using width))

/-- Two successor steps always give the required room, including for an
uncountable multiplier of any prescribed infinite cardinality μ. -/
theorem at_second_successor_times (μ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ)
    (β : Ordinal.{0}) (width : β.card ≤ μ) :
    Erdos601.HasPathOrIndepSetOfType.{0} ((Order.succ (Order.succ μ)).ord * β) := by
  apply at_initial_times_below_cofinality μ (Order.succ (Order.succ μ)) infinite _ β width
  rw [(Cardinal.isRegular_succ (infinite.trans (Order.le_succ μ))).cof_ord]
  exact Order.lt_succ _

end OrdinalRay

#print axioms OrdinalRay.mk_projectedNeighbors_le
#print axioms OrdinalRay.independent_columns_below_cofinality
#print axioms OrdinalRay.at_initial_times_of_columns
#print axioms OrdinalRay.at_initial_times_below_cofinality

#print axioms OrdinalRay.at_second_successor_times
