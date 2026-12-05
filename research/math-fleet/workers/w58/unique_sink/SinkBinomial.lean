import SinkOutmap

/-! Evaluate the absolute binomial moment of the separating outmap by a
telescoping signed sum, giving the sharp finite numerical upper bound. -/

open Finset
open scoped BigOperators

namespace MathFleet.W58.SinkOutmap

private def driftTerm (n k : ℕ) : ℤ :=
  ((n+1).choose k : ℤ) * ((n : ℤ) + 1 - 2 * (k : ℤ))

private theorem drift_step (n k : ℕ) :
    driftTerm n (k+1) =
      ((n : ℤ)+1) * (n.choose (k+1) : ℤ) - ((n : ℤ)+1) * (n.choose k : ℤ) := by
  have hp : ((n+1).choose (k+1) : ℤ) = (n.choose k : ℤ) + (n.choose (k+1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  have hm : ((n : ℤ)+1) * (n.choose k : ℤ) =
      ((n+1).choose (k+1) : ℤ) * ((k : ℤ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hp' := congrArg (fun t : ℤ => ((n : ℤ)+1)*t) hp
  unfold driftTerm
  push_cast
  nlinarith only [hp', hm]

private theorem partial_drift (n t : ℕ) :
    (∑ k ∈ range (t+1), driftTerm n k) = ((n : ℤ)+1) * (n.choose t : ℤ) := by
  induction t with
  | zero => simp [driftTerm]
  | succ t ih =>
    rw [sum_range_succ, ih, drift_step]
    ring

/-- On the (n+1)-cube, the unnormalized first absolute signed moment equals
twice the dimension times the central binomial coefficient of the n-cube. -/
theorem abs_binomial_moment (n : ℕ) :
    (∑ k ∈ range (n+2), ((n+1).choose k : ℤ) * |2*(k : ℤ)-((n : ℤ)+1)|) =
      2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
  have whole : (∑ k ∈ range (n+2), driftTerm n k) = 0 := by
    simpa only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero]
      using partial_drift n (n+1)
  have cutoff : (range (n+2)).filter (fun k => k < n/2+1) = range (n/2+1) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  have low : (∑ k ∈ range (n+2), if k < n/2+1 then driftTerm n k else 0) =
      ((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
    rw [← Finset.sum_filter, cutoff, partial_drift]
  have signTerm (k : ℕ) :
      ((n+1).choose k : ℤ) * |2*(k : ℤ)-((n : ℤ)+1)| =
        2*(if k < n/2+1 then driftTerm n k else 0) - driftTerm n k := by
    by_cases hk : k < n/2+1
    · have hlo : 2*(k : ℤ) - ((n : ℤ)+1) ≤ 0 := by omega
      rw [if_pos hk, abs_of_nonpos hlo]
      unfold driftTerm
      ring
    · have hhi : 0 ≤ 2*(k : ℤ) - ((n : ℤ)+1) := by omega
      rw [if_neg hk, abs_of_nonneg hhi]
      unfold driftTerm
      ring
  simp_rw [signTerm]
  rw [sum_sub_distrib, ← mul_sum, low, whole]
  ring

theorem signed_central_upper {n : ℕ} {F : Cube (Fin (n+1)) → Cube (Fin (n+1))}
    (h : Separates F) :
    (∑ x, centeredDegree F x) ≤ 2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
  calc
    _ ≤ ∑ k ∈ range (n+2), ((n+1).choose k : ℤ) * |2*(k : ℤ)-((n : ℤ)+1)| := by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using signed_binomial_upper h
    _ = _ := abs_binomial_moment n

/-- The complete folded degree distribution is the folded binomial law. -/
theorem folded_degree_law {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid A]
    {F : Cube ι → Cube ι} (h : Separates F) (test : ℤ → A) :
    (∑ x, test |centeredDegree F x|) =
      ∑ k ∈ range (Fintype.card ι+1),
        (Fintype.card ι).choose k • test |2*(k : ℤ) - (Fintype.card ι : ℤ)| := by
  let f (k : ℕ) := test |2*(k : ℤ) - (Fintype.card ι : ℤ)|
  calc
    _ = ∑ y : Cube ι, test |signedWeight y| := by
      simp_rw [abs_centeredDegree]
      exact Equiv.sum_comp (outEquiv F h) (fun y => test |signedWeight y|)
    _ = ∑ s : Finset ι, f s.card :=
      Equiv.sum_comp supportEquiv (fun s : Finset ι => f s.card)
    _ = _ := by
      simpa only [powerset_univ, card_univ, f] using
        Finset.sum_powerset_apply_card (x := (univ : Finset ι)) f

/-- At equality the entire centered degree histogram is determined. -/
theorem degree_law_at_equality {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid A]
    {F : Cube ι → Cube ι} (h : Separates F)
    (hmax : (∑ x, centeredDegree F x) = ∑ y : Cube ι, |signedWeight y|) (test : ℤ → A) :
    (∑ x, test (centeredDegree F x)) =
      ∑ k ∈ range (Fintype.card ι+1),
        (Fintype.card ι).choose k • test |2*(k : ℤ) - (Fintype.card ι : ℤ)| := by
  have hx := (signed_eq_iff h).mp hmax
  calc
    _ = ∑ x, test |centeredDegree F x| :=
      sum_congr rfl fun x _ => congrArg test (abs_of_nonneg (hx x)).symm
    _ = _ := folded_degree_law h test

#print axioms folded_degree_law
#print axioms degree_law_at_equality
#print axioms abs_binomial_moment
#print axioms signed_central_upper

end MathFleet.W58.SinkOutmap
