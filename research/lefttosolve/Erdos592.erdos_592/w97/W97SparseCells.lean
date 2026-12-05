/- SPDX-License-Identifier: Apache-2.0 -/
import W97OrderedBranches

/-!
The natural numbering of cells specifies when each choice is made. The
relation `before` describes their order in the host, which can present an
arbitrary countably infinite well-order. Every cell supplies an infinite
list of candidates. An edge exceptional for one chosen vertex can be
avoided by going far enough into the list of the next cell.
-/
namespace W97SparseCells
open W97OrderedBranches
universe u
variable {V : Type u}

theorem independent_of_eventual_nonadjacency
    (adj ltV : V → V → Prop) (before : Nat → Nat → Prop)
    (symm : ∀ x y, adj x y → adj y x) (loopless : ∀ x, ¬ adj x x)
    (irV : ∀ x, ¬ ltV x x) (irI : ∀ i, ¬ before i i)
    (cell : Nat → Nat → V)
    (disjoint : ∀ i j, i ≠ j → ∀ k l, cell i k ≠ cell j l)
    (ordered : ∀ i j, i ≠ j → ∀ k l, ltV (cell i k) (cell j l) ↔ before i j)
    (sparse : ∀ i j, i < j → ∀ k, ∃ N, ∀ l, N ≤ l → ¬ adj (cell i k) (cell j l)) :
    ∃ choice : Nat → Nat, IndependentCopy before ltV adj (fun i => cell i (choice i)) := by
  classical
  let cut (i k j : Nat) := if h : i < j then Classical.choose (sparse i j h k) else 0
  have miss (i k j : Nat) (h : i < j) (l : Nat) (hl : cut i k j ≤ l) :
      ¬ adj (cell i k) (cell j l) := by
    exact Classical.choose_spec (sparse i j h k) l (by simpa [cut,h] using hl)
  let budget : Nat → Nat → Nat := Nat.rec (fun _ => 0)
    (fun i old j => max (old j) (cut i (old i) j))
  have mono (a b j : Nat) (hab : a ≤ b) : budget a j ≤ budget b j := by
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
  let choice (i : Nat) := budget i i
  have forward (i j : Nat) (h : i < j) :
      ¬ adj (cell i (choice i)) (cell j (choice j)) :=
    miss i (choice i) j h (choice j) (Nat.le_trans
      (Nat.le_max_right (budget i j) _) (mono (i+1) j j h))
  refine ⟨choice, ?_, ?_, ?_⟩
  · intro i j eq
    exact Classical.byContradiction (fun h => disjoint i j h _ _ eq)
  · intro i j
    by_cases e : i = j
    · subst j
      exact ⟨fun h => (irV _ h).elim, fun h => (irI _ h).elim⟩
    · exact ordered i j e _ _
  · intro i j edge
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact forward i j lt edge
    · subst j; exact loopless _ edge
    · exact forward j i gt (symm _ _ edge)

/-- Finite exceptional lists per vertex per cell suffice. No uniform bound
across cells or vertices, and no bound on total exceptional degree, is used. -/
theorem independent_of_finite_exceptions
    (adj ltV : V → V → Prop) (before : Nat → Nat → Prop)
    (symm : ∀ x y, adj x y → adj y x) (loopless : ∀ x, ¬ adj x x)
    (irV : ∀ x, ¬ ltV x x) (irI : ∀ i, ¬ before i i)
    (cell : Nat → Nat → V)
    (disjoint : ∀ i j, i ≠ j → ∀ k l, cell i k ≠ cell j l)
    (ordered : ∀ i j, i ≠ j → ∀ k l, ltV (cell i k) (cell j l) ↔ before i j)
    (exceptions : ∀ i j, i < j → ∀ k, ∃ bad : List Nat,
      ∀ l, adj (cell i k) (cell j l) → l ∈ bad) :
    ∃ choice : Nat → Nat, IndependentCopy before ltV adj (fun i => cell i (choice i)) := by
  apply independent_of_eventual_nonadjacency adj ltV before symm loopless irV irI cell disjoint ordered
  intro i j h k
  obtain ⟨bad, covers⟩ := exceptions i j h k
  have bounded (s : List Nat) : ∃ N, ∀ l, l ∈ s → l < N := by
    induction s with
    | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
    | cons a s ih =>
      obtain ⟨N, hn⟩ := ih
      refine ⟨max (a+1) N, fun l h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.lt_of_lt_of_le (hn l h') (Nat.le_max_right _ _)
  obtain ⟨N,hN⟩ := bounded bad
  exact ⟨N,fun l hl e => (Nat.not_lt_of_ge hl) (hN l (covers l e))⟩

#print axioms independent_of_eventual_nonadjacency
#print axioms independent_of_finite_exceptions
end W97SparseCells
