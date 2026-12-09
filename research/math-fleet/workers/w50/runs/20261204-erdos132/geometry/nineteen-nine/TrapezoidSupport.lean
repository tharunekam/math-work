module
public import DomainTrace
public import TrapezoidPartners
public section

namespace Erdos132.TrapezoidSupport

open Erdos132.DomainTrace

@[expose] def active {n m : Nat} (left right : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.image left ∪ Finset.univ.image right

@[expose] def Compatible {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) (levels : Finset (Fin k)) : Prop :=
  ∀ pair, ∃ i : Fin levels.card,
    levels.orderEmbOfFin rfl i ∈ domains (left pair) ∧
    levels.orderEmbOfFin rfl (Fin.rev i) ∈ domains (right pair)

@[expose] instance compatibleDecidable {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) (levels : Finset (Fin k)) :
    Decidable (Compatible left right domains levels) := by
  unfold Compatible
  infer_instance

@[expose] def viable {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun levels => levels.Nonempty ∧ Compatible left right domains levels)

/-- Union of the supported endpoint colours over every viable reversed table. -/
@[expose] def Supported {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) (edge : Fin n) (colour : Fin k) : Prop :=
  ∃ levels ∈ viable left right domains, ∃ pair, ∃ i : Fin levels.card,
    (left pair = edge ∧ colour = levels.orderEmbOfFin rfl i ∧
      levels.orderEmbOfFin rfl (Fin.rev i) ∈ domains (right pair)) ∨
    (right pair = edge ∧ colour = levels.orderEmbOfFin rfl (Fin.rev i) ∧
      levels.orderEmbOfFin rfl i ∈ domains (left pair))

@[expose] instance supportedDecidable {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) (edge : Fin n) (colour : Fin k) :
    Decidable (Supported left right domains edge colour) := by
  unfold Supported
  infer_instance

@[expose] def refine {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) : Domains n k :=
  fun edge => (domains edge).filter (fun colour =>
    edge ∈ active left right → Supported left right domains edge colour)

/-- The same table witnesses every pair and every physical edge value. -/
theorem witness {n m k : Nat} (nonempty : 0 < m) (left right : Fin m → Fin n)
    (value : Fin k → ℝ) (increasing : StrictMono value)
    (positive : ∀ label, 0 < value label) (product : ℝ)
    {actual : Fin n → Fin k} {domains : Domains n k}
    (paired : ∀ pair, value (actual (left pair)) * value (actual (right pair)) = product)
    (agrees : Fits domains actual) :
    ∃ levels ∈ viable left right domains, ∀ pair, ∃ i : Fin levels.card,
      actual (left pair) = levels.orderEmbOfFin rfl i ∧
      actual (right pair) = levels.orderEmbOfFin rfl (Fin.rev i) := by
  obtain ⟨levels, inhabited, positions⟩ := TrapezoidPartners.family_positions nonempty
    (fun pair => actual (left pair)) (fun pair => actual (right pair))
    value increasing positive product paired
  refine ⟨levels, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inhabited, ?_⟩, positions⟩
  intro pair
  obtain ⟨i, first, second⟩ := positions pair
  refine ⟨i, ?_, ?_⟩
  · rw [← first]
    exact agrees (left pair)
  · rw [← second]
    exact agrees (right pair)

theorem refine_subset {n m k : Nat} (left right : Fin m → Fin n)
    (domains : Domains n k) (edge : Fin n) :
    refine left right domains edge ⊆ domains edge := by
  intro colour member
  exact (Finset.mem_filter.mp member).1

/-- The union-based filter used by the production search preserves all actual ranks. -/
theorem fits_refine {n m k : Nat} (nonempty : 0 < m) (left right : Fin m → Fin n)
    (value : Fin k → ℝ) (increasing : StrictMono value)
    (positive : ∀ label, 0 < value label) (product : ℝ)
    {actual : Fin n → Fin k} {domains : Domains n k}
    (paired : ∀ pair, value (actual (left pair)) * value (actual (right pair)) = product)
    (agrees : Fits domains actual) : Fits (refine left right domains) actual := by
  obtain ⟨levels, member, positions⟩ :=
    witness nonempty left right value increasing positive product paired agrees
  intro edge
  refine Finset.mem_filter.mpr ⟨agrees edge, ?_⟩
  intro incident
  rcases Finset.mem_union.mp incident with onLeft | onRight
  · obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp onLeft
    obtain ⟨i, first, second⟩ := positions pair
    refine ⟨levels, member, pair, i, Or.inl ⟨rfl, first, ?_⟩⟩
    rw [← second]
    exact agrees (right pair)
  · obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp onRight
    obtain ⟨i, first, second⟩ := positions pair
    refine ⟨levels, member, pair, i, Or.inr ⟨rfl, second, ?_⟩⟩
    rw [← first]
    exact agrees (left pair)

/-- Absence of a viable table excludes a positive equal-product realization. -/
theorem empty_excludes {n m k : Nat} (nonempty : 0 < m) (left right : Fin m → Fin n)
    (value : Fin k → ℝ) (increasing : StrictMono value)
    (positive : ∀ label, 0 < value label) (product : ℝ)
    {actual : Fin n → Fin k} {domains : Domains n k}
    (paired : ∀ pair, value (actual (left pair)) * value (actual (right pair)) = product)
    (agrees : Fits domains actual) (empty : viable left right domains = ∅) : False := by
  obtain ⟨levels, member, _⟩ :=
    witness nonempty left right value increasing positive product paired agrees
  simpa [empty] using member

end Erdos132.TrapezoidSupport

#print axioms Erdos132.TrapezoidSupport.witness
#print axioms Erdos132.TrapezoidSupport.refine_subset
#print axioms Erdos132.TrapezoidSupport.fits_refine
#print axioms Erdos132.TrapezoidSupport.empty_excludes
