import Rule30EasternOddScales

/-! Rowland's rightmost-run valuation formula in the singleton coordinates
of Formal Conjectures. Rowland, Local nested structure in rule 30 (2006),
section 3, identifies the run in generation t with a(ord₂(t+1)). OEIS
A094603 numbers that generation t+1, and A094604 records the dyadic
subsequence. This module relates those horizontal runs to W51's aligned
vertical first-disagreement results. -/
namespace W51.RowlandValuation
open W51.Rewind W51.DyadicAncestors W51.EasternFirstArrival W51.EasternOddScales

private theorem white_beyond (t : ℕ) : ∃ j : ℕ, actual t j=false :=
  ⟨2*t+1,W51.Rule30Strip.left_exterior t _ (by omega)⟩

/-- Number of consecutive black cells read westwards from the right edge. -/
noncomputable def rightRun (t : ℕ) : ℕ := Nat.find (white_beyond t)

private theorem seed_from_black : actual 0=step (fun _ => true) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    have off : actual 0 (j+1)=false :=
      W51.Rule30Strip.left_exterior 0 _ (by omega)
    rw [off]
    cases j <;> rfl

theorem rightRun_firstMismatch (t : ℕ) :
    rightRun t=firstMismatch (t+1) (by omega) := by
  let k := rightRun t
  let black : Row := fun _ => true
  have low (j : ℕ) (before : j<k) : black j=actual t j := by
    cases color : actual t j with
    | false => exact False.elim (Nat.find_min (white_beyond t) before color)
    | true => rfl
  have last : actual t k=false := Nat.find_spec (white_beyond t)
  have successor : actual (t+1)=step (actual t) := by
    simpa only [Function.iterate_one] using actual_add t 1
  have below (j : ℕ) (hj : j<k) : actual 0 j=actual (t+1) j := by
    rw [successor,seed_from_black]
    exact step_local black (actual t) j (fun i hi => low i (by omega))
  have differs : actual 0 k≠actual (t+1) k := by
    intro equal
    have same (i : ℕ) (hi : i≤k) : step black i=step (actual t) i := by
      have raw : actual 0 i=actual (t+1) i := by
        rcases lt_or_eq_of_le hi with earlier | rfl
        · exact below i earlier
        · exact equal
      simpa only [successor,seed_from_black] using raw
    have previous := back_local (step black) (step (actual t)) k same
    rw [back_step,back_step,last] at previous
    contradiction
  have witness := first_at_depth 0 (t+1) k below differs
  change k=firstMismatch (t+1) (by omega)
  rcases lt_trichotomy k (firstMismatch (t+1) (by omega)) with early | eq | late
  · exact False.elim (witness.2 (firstMismatch_min (t+1) (by omega) k early))
  · exact eq
  · exact False.elim (firstMismatch_spec (t+1) (by omega) (witness.1 _ late))

/-- OEIS A094603 starts at index one. -/
noncomputable def A094603 (n : ℕ) : ℕ := rightRun (n-1)

/-- OEIS A094604 starts at index zero. -/
noncomputable def A094604 (k : ℕ) : ℕ := A094603 (2^k)

theorem positive_index (n : ℕ) (on : 0<n) :
    A094603 n=firstMismatch n on := by
  unfold A094603
  have source := rightRun_firstMismatch (n-1)
  simpa only [Nat.sub_add_cancel on] using source

theorem odd_multiple (p a : ℕ) (positive : 0<p) :
    A094603 (p*(2*a+1))=A094603 p := by
  rw [positive_index _ (Nat.mul_pos positive (by omega)),positive_index _ positive]
  exact firstMismatch_odd_factor p a positive

theorem valuation_formula (n : ℕ) (nonzero : n≠0) :
    A094603 n=A094604 (n.factorization 2) := by
  let q := n / 2^(n.factorization 2)
  have factor : 2^(n.factorization 2)*q=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have oddPart : ¬2∣q := Nat.not_dvd_ordCompl Nat.prime_two nonzero
  have shape : 2*(q/2)+1=q := by omega
  calc
    A094603 n = A094603 (2^(n.factorization 2)*q) := congrArg A094603 factor.symm
    _ = A094603 (2^(n.factorization 2)*(2*(q/2)+1)) :=
      congrArg (fun z => A094603 (2^(n.factorization 2)*z)) shape.symm
    _ = A094604 (n.factorization 2) := odd_multiple _ _ (Nat.two_pow_pos _)

theorem strict_records : StrictMono A094604 := by
  intro i j earlier
  change A094603 (2^i)<A094603 (2^j)
  rw [positive_index _ (Nat.two_pow_pos i),positive_index _ (Nat.two_pow_pos j)]
  exact dyadic_strict earlier

#print axioms rightRun_firstMismatch
#print axioms positive_index
#print axioms odd_multiple
#print axioms valuation_formula
#print axioms strict_records
end W51.RowlandValuation
