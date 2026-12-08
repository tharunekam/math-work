import WitegChoiceCoverage
import WitegTagConsume

/-! Build the actual next resource list of the H3 traversal. Sorting the
retained tags with the newly processed primes preserves the residual product. -/
namespace WitegChildState

abbrev kept (tags : List Nat) (chosen : List (Nat × Nat)) : Nat × List Nat :=
  WitegTagConsume.consume tags (tags.prod / (chosen.map Prod.snd).prod)

def nextTags (tags : List Nat) (chosen : List (Nat × Nat)) : List Nat :=
  (chosen.map Prod.fst ++ (kept tags chosen).2).mergeSort

private theorem prod_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

/-- The genuine slab is represented by a visited selection. Its consumption
takes the success branch, and the sorted child ledger is still valid. Every
child resource is either a processed genuine prime or an old tag. -/
theorem represents_slab {tags later : List Nat} {actual candidates : List (Nat × Nat)}
    {L remaining : Nat}
    (tagpos : ∀ q ∈ tags, 0 < q)
    (tagprime : ∀ q ∈ tags, ∀ d, d ∣ q → d=1 ∨ d=q)
    (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ d ∈ actual.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ d, d ∣ q → d=1 ∨ d=q)
    (ledger : (actual.map Prod.snd).prod * remaining ∣
      tags.prod * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm actual ∧ (kept tags chosen).1 = 1 ∧
      remaining ∣ (nextTags tags chosen).prod * later.prod ∧
      ∀ q ∈ nextTags tags chosen, q ∈ actual.map Prod.fst ∨ q ∈ tags := by
  obtain ⟨chosen, choice, perm, inv⟩ :=
    WitegChoiceCoverage.child_exists distinct covered small large prime ledger
  have affordable : (chosen.map Prod.snd).prod ∣ tags.prod :=
    of_decide_eq_true (List.mem_filter.mp choice).2
  have divides : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm, Nat.mul_div_cancel' affordable]⟩
  obtain ⟨one, prod, sub⟩ := WitegTagConsume.consume_exact tagpos tagprime divides
  change (kept tags chosen).1 = 1 at one
  change (kept tags chosen).2.prod = _ at prod
  change (kept tags chosen).2.reverse.Sublist tags at sub
  refine ⟨chosen, choice, perm, one, ?_, ?_⟩
  · have sorted := prod_perm (List.mergeSort_perm (chosen.map Prod.fst ++ (kept tags chosen).2) (fun a b => decide (a ≤ b)))
    unfold nextTags
    rw [sorted, List.prod_append, prod, Nat.mul_comm (chosen.map Prod.fst).prod]
    exact inv
  · intro q hq
    rw [nextTags, List.mem_mergeSort, List.mem_append] at hq
    rcases hq with fresh | old
    · exact Or.inl ((perm.map Prod.fst).mem_iff.mp fresh)
    · exact Or.inr (sub.subset (by simpa using old))

end WitegChildState
