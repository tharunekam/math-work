import Mathlib

/-! # Aligned tails of finite-state paths that cannot remerge

An arbitrary observation can be read from a hidden finite state. Suppose
that visits to the same state at a specified sequence of epochs give paths
which, once unequal, stay unequal at all later common offsets. Then two
different epochs have identical complete futures.
-/

namespace W51.NoRemerge

private theorem cofinal_fiber {S : Type*} [Finite S] (f : ℕ → S) :
    ∃ v, ∀ bound : ℕ, ∃ t ≥ bound, f t = v := by
  classical
  obtain ⟨v, inf⟩ := Finite.exists_infinite_fiber f
  refine ⟨v, fun bound => ?_⟩
  have fi : Set.Infinite (f ⁻¹' {v}) := Set.infinite_coe_iff.mp inf
  have fr : ∃ᶠ t in Filter.atTop, t ∈ f ⁻¹' {v} := Nat.frequently_atTop_iff_infinite.mpr fi
  obtain ⟨t, ht, mem⟩ := Filter.frequently_atTop.mp fr bound
  exact ⟨t, ht, mem⟩

private theorem cofinal_sequence {S : Type*} [Finite S] (f : ℕ → S) :
    ∃ (idx : ℕ → ℕ) (v : S), StrictMono idx ∧ ∀ i, f (idx i) = v := by
  classical
  obtain ⟨v,hits⟩ := cofinal_fiber f
  choose pick beyond at_v using hits
  let idx : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (pick 0) (fun _ old => pick (old+1))
  refine ⟨idx,v,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    exact beyond (idx i+1)
  · intro i
    cases i with
    | zero => exact at_v 0
    | succ i => exact at_v (idx i+1)

/-- Among coinitial epoch paths in a finite state space, permanent separation
after the first unequal mode forces two whole futures to agree. -/
theorem equal_future {S : Type*} [Fintype S] (x : ℕ → S) (start : ℕ → ℕ)
    (separate : ∀ i j, x (start i) = x (start j) → ∀ k,
      x (start i+k) ≠ x (start j+k) → ∀ h ≥ k, x (start i+h) ≠ x (start j+h)) :
    ∃ i j : ℕ, i < j ∧ ∀ k, x (start i+k) = x (start j+k) := by
  classical
  by_contra noPair
  obtain ⟨idx,v,strict,common⟩ := cofinal_sequence (fun i => x (start i))
  let D := Fintype.card S
  let ep (a : Fin (D+1)) := idx a.val
  have fork (a b : Fin (D+1)) (ne : a ≠ b) :
      ∃ k, x (start (ep a)+k) ≠ x (start (ep b)+k) := by
    by_contra! same
    rcases lt_or_gt_of_ne ne with h | h
    · exact noPair ⟨ep a, ep b, strict (show a.val < b.val from h), same⟩
    · exact noPair ⟨ep b, ep a, strict (show b.val < a.val from h), fun k => (same k).symm⟩
  let lag (a b : Fin (D+1)) : ℕ := if ne : a=b then 0 else (fork a b ne).choose
  let horizon := Finset.univ.sup fun a : Fin (D+1) => Finset.univ.sup (lag a)
  have bound (a b : Fin (D+1)) : lag a b ≤ horizon := by
    exact (Finset.le_sup (f := lag a) (Finset.mem_univ b)).trans
      (Finset.le_sup (f := fun a : Fin (D+1) => Finset.univ.sup (lag a)) (Finset.mem_univ a))
  let atH (a : Fin (D+1)) := x (start (ep a)+horizon)
  obtain ⟨a,b,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt atH (by simp [D])
  have diff : x (start (ep a)+lag a b) ≠ x (start (ep b)+lag a b) := by
    simpa only [lag, dif_neg ne] using (fork a b ne).choose_spec
  have initial := (common a.val).trans (common b.val).symm
  exact (separate (ep a) (ep b) initial (lag a b) diff horizon (bound a b)) same

end W51.NoRemerge
