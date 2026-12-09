import Mathlib
import TrapezoidProduct

namespace Erdos132.TrapezoidPartners

/-- An order-reversing self-map of a finite linear order reverses its sorted enumeration. -/
theorem antitone_reversal {α : Type*} [LinearOrder α] (levels : Finset α)
    (partner : levels → levels) (reverses : StrictAnti partner)
    (i : Fin levels.card) :
    (partner (levels.orderIsoOfFin rfl i) : α) =
      levels.orderEmbOfFin rfl (Fin.rev i) := by
  let enumerate := levels.orderIsoOfFin rfl
  have increasing : StrictMono
      (fun j : Fin levels.card => (partner (enumerate (Fin.rev j)) : α)) := by
    intro a b before
    exact reverses (enumerate.strictMono (Fin.rev_strictAnti before))
  have unique := Finset.orderEmbOfFin_unique (s := levels) rfl
    (fun j => (partner (enumerate (Fin.rev j))).property) increasing
  have atIndex := congrFun unique (Fin.rev i)
  simpa only [enumerate, Fin.rev_rev] using atIndex

/-- Closure under a fixed positive product forces every sorted position to pair
with its reversed position. -/
theorem positive_product_reversal {k : Nat} (levels : Finset (Fin k))
    (value : Fin k → ℝ) (increasing : StrictMono value)
    (positive : ∀ label, 0 < value label) (product : ℝ)
    (closed : ∀ label ∈ levels, ∃ other ∈ levels, value label * value other = product)
    (i : Fin levels.card) :
    value (levels.orderEmbOfFin rfl i) *
      value (levels.orderEmbOfFin rfl (Fin.rev i)) = product := by
  classical
  let partner : levels → levels := fun label =>
    ⟨Classical.choose (closed label label.property),
      (Classical.choose_spec (closed label label.property)).1⟩
  have paired (label : levels) :
      value label * value (partner label) = product :=
    (Classical.choose_spec (closed label label.property)).2
  have reverses : StrictAnti partner := by
    intro a b before
    change (partner b : Fin k) < (partner a : Fin k)
    apply increasing.lt_iff_lt.mp
    exact Erdos132.TrapezoidProduct.partner_order (positive a) (positive (partner b))
      ((paired a).trans (paired b).symm) (increasing before)
  have reversed := antitone_reversal levels partner reverses i
  have equation := paired (levels.orderIsoOfFin rfl i)
  rw [reversed] at equation
  exact equation

/-- Every pair with the prescribed product occurs in the reversed sorted table. -/
theorem product_pair_positions {k : Nat} (levels : Finset (Fin k))
    (value : Fin k → ℝ) (increasing : StrictMono value)
    (positive : ∀ label, 0 < value label) (product : ℝ)
    (closed : ∀ label ∈ levels, ∃ other ∈ levels, value label * value other = product)
    {a b : Fin k} (first : a ∈ levels)
    (paired : value a * value b = product) :
    ∃ i : Fin levels.card,
      a = levels.orderEmbOfFin rfl i ∧
      b = levels.orderEmbOfFin rfl (Fin.rev i) := by
  let i := (levels.orderIsoOfFin rfl).symm ⟨a, first⟩
  have firstIndex : levels.orderEmbOfFin rfl i = a :=
    congrArg Subtype.val ((levels.orderIsoOfFin rfl).apply_symm_apply ⟨a, first⟩)
  have reversed := positive_product_reversal levels value increasing positive product closed i
  rw [firstIndex] at reversed
  have equalProduct :
      value a * (value b - value (levels.orderEmbOfFin rfl (Fin.rev i))) = 0 := by
    linear_combination paired - reversed
  have equalValue : value b = value (levels.orderEmbOfFin rfl (Fin.rev i)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp equalProduct).resolve_left (ne_of_gt (positive a)))
  exact ⟨i, firstIndex.symm, increasing.injective equalValue⟩

/-- One nonempty reversed-subset table supports an entire family of equal products. -/
theorem family_positions {m k : Nat} (nonempty : 0 < m)
    (left right : Fin m → Fin k) (value : Fin k → ℝ)
    (increasing : StrictMono value) (positive : ∀ label, 0 < value label)
    (product : ℝ) (paired : ∀ pair, value (left pair) * value (right pair) = product) :
    ∃ levels : Finset (Fin k), levels.Nonempty ∧
      ∀ pair, ∃ i : Fin levels.card,
        left pair = levels.orderEmbOfFin rfl i ∧
        right pair = levels.orderEmbOfFin rfl (Fin.rev i) := by
  classical
  let levels := Finset.univ.image left ∪ Finset.univ.image right
  have first (pair : Fin m) : left pair ∈ levels :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨pair, Finset.mem_univ _, rfl⟩)
  have second (pair : Fin m) : right pair ∈ levels :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pair, Finset.mem_univ _, rfl⟩)
  have closed : ∀ label ∈ levels, ∃ other ∈ levels, value label * value other = product := by
    intro label member
    rcases Finset.mem_union.mp member with onLeft | onRight
    · obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp onLeft
      exact ⟨right pair, second pair, paired pair⟩
    · obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp onRight
      exact ⟨left pair, first pair, by simpa only [mul_comm] using paired pair⟩
  refine ⟨levels, ⟨left ⟨0, nonempty⟩, first _⟩, ?_⟩
  intro pair
  exact product_pair_positions levels value increasing positive product closed
    (first pair) (paired pair)

end Erdos132.TrapezoidPartners

#print axioms Erdos132.TrapezoidPartners.antitone_reversal
#print axioms Erdos132.TrapezoidPartners.positive_product_reversal
#print axioms Erdos132.TrapezoidPartners.product_pair_positions
#print axioms Erdos132.TrapezoidPartners.family_positions
