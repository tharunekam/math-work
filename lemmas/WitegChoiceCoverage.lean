import WitegFiniteAbundance

/-! Pass from per-donor candidate coverage to a single child of the search.
The genuine donors may arrive in a different order from the enumeration,
and the candidate generator is allowed to return extra or repeated pairs. -/
namespace WitegChoiceCoverage

theorem select_sublist {α : Type} [DecidableEq α] {actual candidates : List α}
    (distinct : actual.Nodup) (covered : actual ⊆ candidates) :
    ∃ selected : List α, selected.Sublist candidates ∧ selected.Perm actual := by
  induction candidates generalizing actual with
  | nil =>
    cases actual with
    | nil => exact ⟨[], .slnil, .nil⟩
    | cons x xs => exact False.elim (List.not_mem_nil (covered (show x ∈ x :: xs by simp)))
  | cons x xs ih =>
    by_cases found : x ∈ actual
    · have rest : actual.erase x ⊆ xs := by
        intro y hy
        obtain ⟨hne, member⟩ := distinct.mem_erase_iff.mp hy
        exact (List.mem_cons.mp (covered member)).resolve_left hne
      obtain ⟨selected, sub, perm⟩ := ih (distinct.erase x) rest
      exact ⟨x :: selected, .cons_cons x sub, (perm.cons x).trans (List.perm_cons_erase found).symm⟩
    · have rest : actual ⊆ xs := by
        intro y hy
        exact (List.mem_cons.mp (covered hy)).resolve_left (fun h => found (h ▸ hy))
      obtain ⟨selected, sub, perm⟩ := ih distinct rest
      exact ⟨selected, .cons x sub, perm⟩

private theorem perm_prod {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

/-- A complete branch exists even when the donor list and the computed
candidate list use different orders. Its remaining divisor invariant uses
the actual pool and actual future primes. -/
theorem child_exists {pool L remainingCost : Nat} {candidates actual : List (Nat × Nat)}
    {later : List Nat} (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ d ∈ actual.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (actual.map Prod.snd).prod * remainingCost ∣
      pool * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ selected ∈ WitegFiniteAbundance.admissibleChoices pool candidates,
      selected.Perm actual ∧ remainingCost ∣
        ((pool / (selected.map Prod.snd).prod) * (selected.map Prod.fst).prod) * later.prod := by
  obtain ⟨selected, sub, perm⟩ := select_sublist distinct covered
  have sameCosts := perm.map Prod.snd
  have samePrimes := (perm.map Prod.fst).append_right later
  have choice := WitegFiniteAbundance.selection_preserves_ledger sub
    (fun d hd => small d (sameCosts.mem_iff.mp hd))
    (fun q hq => large q (samePrimes.mem_iff.mp hq))
    (fun q hq => prime q (samePrimes.mem_iff.mp hq))
    (by simpa only [perm_prod sameCosts, perm_prod (perm.map Prod.fst)] using ledger)
  exact ⟨selected, choice.1, perm, choice.2⟩

end WitegChoiceCoverage
