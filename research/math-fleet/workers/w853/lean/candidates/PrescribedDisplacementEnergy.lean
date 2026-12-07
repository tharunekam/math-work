import Mathlib

open scoped BigOperators

namespace MathFleet.W853

private theorem abs_le_square (t : ℤ) : |t| ≤ t^2 := by
  rcases eq_or_ne t 0 with h | h
  · simp [h]
  · have one : (1 : ℤ) ≤ |t| := by
      have pos := abs_pos.mpr h
      omega
    nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) (sub_nonneg.mpr one)]

/-- For a permutation of integral labels the known displacement on any subset
entails a minimum remaining cost. A single band of displacement k costs
at least k(k+1) in the full squared displacement. -/
theorem prescribed_displacement_energy :
    ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (a : Fin n → ℤ),
    let d := fun i => a (p i) - a i
    (∀ S : Finset (Fin n), (∑ i ∈ S, (d i)^2) + |∑ i ∈ S, d i| ≤ ∑ i, (d i)^2) ∧
    (∀ j : Fin n, |d j| * (|d j| + 1) ≤ ∑ i, (d i)^2) := by
  classical
  intro n p a
  let d (i : Fin n) : ℤ := a (p i) - a i
  change (∀ S : Finset (Fin n), (∑ i ∈ S, (d i)^2) + |∑ i ∈ S, d i| ≤ ∑ i, (d i)^2) ∧ _
  have zero : ∑ i, d i = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, p.sum_comp a, sub_self]
  have general (S : Finset (Fin n)) :
      (∑ i ∈ S, (d i)^2) + |∑ i ∈ S, d i| ≤ ∑ i, (d i)^2 := by
    have balance := Finset.sum_add_sum_compl S d
    rw [zero] at balance
    have upper : (∑ i ∈ Sᶜ, d i) ≤ ∑ i ∈ Sᶜ, (d i)^2 :=
      Finset.sum_le_sum (fun i _ => (le_abs_self (d i)).trans (abs_le_square (d i)))
    have lower : (∑ i ∈ Sᶜ, -(d i)) ≤ ∑ i ∈ Sᶜ, (d i)^2 :=
      Finset.sum_le_sum (fun i _ => (neg_le_abs (d i)).trans (abs_le_square (d i)))
    rw [Finset.sum_neg_distrib] at lower
    have outside : |∑ i ∈ S, d i| ≤ ∑ i ∈ Sᶜ, (d i)^2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← Finset.sum_add_sum_compl S (fun i => (d i)^2)]
    exact add_le_add_left outside _
  refine ⟨general, ?_⟩
  intro j
  have hj := general {j}
  simp only [Finset.sum_singleton] at hj
  change |d j| * (|d j| + 1) ≤ ∑ i, (d i)^2
  nlinarith [sq_abs (d j)]

end MathFleet.W853
