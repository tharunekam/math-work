import QueueOccupationNormalization

noncomputable section

open scoped BigOperators

namespace WastlundQueueOccupationRegular

open WastlundQueueOccupationRow WastlundQueueOccupationMoments
  WastlundQueueOccupationNormalization

private theorem differentiable_descend (nu : ℕ) (t : ℂ → ℂ)
    (e : ℂ → ℕ → ℂ) (ht : DifferentiableAt ℂ t 0) (ht0 : t 0 = 0)
    (he : ∀ r, DifferentiableAt ℂ (fun z => e z r) 0) (length r : ℕ) :
    DifferentiableAt ℂ (fun z => descend nu (t z) (e z) length r) 0 := by
  induction length generalizing r with
  | zero => exact differentiableAt_const _
  | succ length ih =>
    have hrate : DifferentiableAt ℂ (fun z => rate nu (t z) r) 0 := by
      unfold rate
      fun_prop
    have hne : rate nu (t 0) r ≠ 0 := by
      simp only [rate, ht0, mul_zero, sub_zero]
      exact_mod_cast (show nu + (r + 1) ≠ 0 by omega)
    simp only [descend]
    exact ((he r).add ((ih (r+1)).const_mul ((r:ℂ)+1+1))).div hrate hne

private theorem differentiable_occupations (s nu n k i r : ℕ) (e : ℂ → ℕ → ℂ)
    (he : ∀ a, DifferentiableAt ℂ (fun z => e z a) 0) :
    DifferentiableAt ℂ (fun z => occupations s nu (price n k i z) (e z) r) 0 := by
  unfold occupations
  have hp : DifferentiableAt ℂ (price n k i) 0 := by
    change DifferentiableAt ℂ (fun z : ℂ => z / ((n-k+i : ℕ) : ℂ)) 0
    simp only [div_eq_mul_inv]
    fun_prop
  exact differentiable_descend nu (price n k i) e hp (by simp [price]) he (s-r) r

theorem differentiable_stages (m n k i r : ℕ) :
    DifferentiableAt ℂ (fun z => stages m n k z i r) 0 := by
  induction i generalizing r with
  | zero => exact differentiableAt_const _
  | succ i ih =>
    have hu := differentiable_occupations (i+1) (m-(i+1)) n k (i+1)
    cases r with
    | zero => exact hu 0 (fun z => stages m n k z i) ih
    | succ r =>
      exact (hu r (fun z => stages m n k z i) ih).const_mul ((m-(i+1):ℕ):ℂ)

private theorem differentiable_sum (f : ℕ → ℂ → ℂ)
    (hf : ∀ r, DifferentiableAt ℂ (f r) 0) (n : ℕ) :
    DifferentiableAt ℂ (fun z => ∑ r ∈ Finset.range n, f r z) 0 := by
  exact DifferentiableAt.fun_sum (u := Finset.range n) (A := f) (fun r _ => hf r)

/-- Every component of the finite occupation construction is regular at zero, including
the terminal stage and all indices outside the occupied triangle. -/
theorem differentiable_F (m n k i d : ℕ) :
    DifferentiableAt ℂ (fun z => F m n k z i d) 0 := by
  cases d with
  | zero =>
    unfold F incoming
    apply differentiable_sum
    intro r
    exact (differentiable_stages m n k i r).const_mul (c r 0)
  | succ d =>
    have hu (r : ℕ) : DifferentiableAt ℂ (fun z => unscaled m n k z i r) 0 :=
      differentiable_occupations i (m-i) n k i r _ (differentiable_stages m n k (i-1))
    have hs := differentiable_sum (fun r z => c (r+1) (d+1) * unscaled m n k z i r)
      (fun r => (hu r).const_mul _) i
    simpa only [F, occupation, div_eq_mul_inv] using hs.mul_const (rising (m-i) d)⁻¹

end WastlundQueueOccupationRegular
