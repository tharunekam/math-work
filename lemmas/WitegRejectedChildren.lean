module
public import WitegRejectedDispatch
public import Init.Data.List.Sort.Lemmas
public import Init.Data.List.Perm
@[expose] public section
namespace WitegRejectedDispatch
open WitegForest

def insertTag (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertTag x ys

/-- Recheck the proposed tag order as a sorted permutation. -/
def checkedSort (xs : List Nat) : List Nat :=
  let ys := xs.foldr insertTag []
  if xs.Perm ys ∧ ys.Pairwise (· ≤ ·) then ys else xs.mergeSort

theorem checkedSort_eq (xs : List Nat) : checkedSort xs = xs.mergeSort := by
  simp only [checkedSort]
  split
  next h =>
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a b _ _ ab ba
      exact Nat.le_antisymm ab ba
    · exact h.2
    · simpa using (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (by intro a b c ab bc; simpa using Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
        (by intro a b; simp [Nat.le_total]) xs)
    · exact h.1.symm.trans (List.mergeSort_perm xs _).symm
  next => rfl

def checkedNext (s : State) (L : Nat) (ps : List Pair) : List (Option State) :=
  let pool := s.tags.prod
  let choices := WitegFiniteAbundance.admissibleChoices pool ps
  choices.map fun chosen =>
    let left := pool / (chosen.map Prod.snd).prod
    let (remainder, keep) := consume s.tags left
    let donors := chosen.map Prod.fst
    if remainder != 1 then none else
      some ⟨2*L, checkedSort (donors++keep), s.ratio.mul (Fraction.product (donors.map factor))⟩

theorem next_checked (s : State) (L : Nat) (ps : List Pair) :
    nextStates s L ps = checkedNext s L ps := by simp only [nextStates,checkedNext,checkedSort_eq]

theorem search_closed {w e : Nat} {m : Mode} {c : Config}
    (hc : makeConfig w e m = c) (hv : c.valid = true)
    (closed : (visit c (e+2) ⟨2048,[31,223,607],Fraction.one⟩).unresolved = 0) :
    (searchMode w e m).unresolved = 0 := by
  simpa only [searchMode,hc,hv,if_true] using closed
end WitegRejectedDispatch
