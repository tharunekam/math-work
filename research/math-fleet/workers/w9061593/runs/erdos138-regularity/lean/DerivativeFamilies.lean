import DerivativeFiberCounts
import DerivativeFiberScale

namespace E138Regularity.Higher

private theorem rich_count_map {α : Type} (tails : List α) (size : α → Nat) (p D : Nat) :
    richFiberCount p D (tails.map size) =
      (tails.filter (fun t => decide (p ≤ (2 * D) * size t))).length := by
  induction tails with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : p ≤ (2 * D) * size a <;> simp [richFiberCount, h, ih]

/-- From a dense set of tuples with a good orbit certificate, retain a dense
family of common tails. Each tail has many distinct nonzero good shifts.
The predicate may express any certificate, with parameters depending on the
whole tuple. -/
theorem rich_derivative_families {α β : Type} [BEq β] [LawfulBEq β]
    (tails : List α) (shifts : List β) (zeroShift : β) (isGood : α → β → Bool)
    (noRepeats : shifts.Nodup) {D : Nat} (hp : 0 < shifts.length)
    (budget : 4 * D ≤ shifts.length)
    (dense : tails.length * shifts.length ≤ D * (tails.map (fun t =>
      (shifts.filter (isGood t)).length)).sum) :
    ∃ rich : List α, rich.Sublist tails ∧ tails.length ≤ (2 * D) * rich.length ∧
      ∀ t ∈ rich, ∃ good : List β, good.Nodup ∧ shifts.length ≤ (4 * D) * good.length ∧
        ∀ v ∈ good, v ≠ zeroShift ∧ v ∈ shifts ∧ isGood t v = true := by
  let row (t : α) := shifts.filter (isGood t)
  let size (t : α) := (row t).length
  let rich := tails.filter (fun t => decide (shifts.length ≤ (2 * D) * size t))
  have cap : ∀ x ∈ tails.map size, x ≤ shifts.length := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact List.length_filter_le _ _
  have large := derivative_dense_fiber_count hp (tails.map size) cap
    (by simpa only [List.length_map] using dense)
  refine ⟨rich, List.filter_sublist, ?_, ?_⟩
  · simpa only [List.length_map, rich_count_map] using large
  · intro t ht
    have condition : shifts.length ≤ (2 * D) * size t :=
      of_decide_eq_true (List.mem_filter.mp ht).2
    have unique : (row t).Nodup := List.Nodup.sublist List.filter_sublist noRepeats
    let good := (row t).erase zeroShift
    have drop : size t ≤ good.length + 1 := by
      have h := List.le_length_erase (l := row t) (a := zeroShift)
      change (row t).length ≤ ((row t).erase zeroShift).length + 1
      omega
    refine ⟨good, List.Nodup.sublist List.erase_sublist unique,
      derivative_nonzero_fiber_count budget condition drop, ?_⟩
    intro v hv
    have original := List.mem_filter.mp (List.mem_of_mem_erase hv : v ∈ row t)
    refine ⟨?_, original.1, original.2⟩
    intro e
    exact unique.not_mem_erase (e ▸ hv)

/-- The exact prime reserve of the Erdős 138 increment pays the deletion
of the trivial shift at every fixed good tail. -/
theorem registered_derivative_families {α β : Type} [BEq β] [LawfulBEq β]
    (k : Nat) (tails : List α) (shifts : List β) (zeroShift : β) (isGood : α → β → Bool)
    (noRepeats : shifts.Nodup) (hp : 0 < shifts.length)
    (reserve : 2 ^ (2 ^ (3 * 2 ^ (k + 7))) ≤ shifts.length)
    (dense : tails.length * shifts.length ≤ derivativeFiberDenom k * (tails.map (fun t =>
      (shifts.filter (isGood t)).length)).sum) :
    ∃ rich : List α, rich.Sublist tails ∧
      tails.length ≤ (2 * derivativeFiberDenom k) * rich.length ∧
      ∀ t ∈ rich, ∃ good : List β, good.Nodup ∧
        shifts.length ≤ (4 * derivativeFiberDenom k) * good.length ∧
        ∀ v ∈ good, v ≠ zeroShift ∧ v ∈ shifts ∧ isGood t v = true := by
  exact rich_derivative_families tails shifts zeroShift isGood noRepeats hp
    (Nat.le_trans (gain_denominator_pays_fibers k) reserve) dense

end E138Regularity.Higher
