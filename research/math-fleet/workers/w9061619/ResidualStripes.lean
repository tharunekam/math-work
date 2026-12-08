import ProfileSignature

namespace PentominoSigned

private theorem abs_row_sub (i j : Fin 3) (p : ℕ × ℕ) :
    |rowWeight i p - rowWeight j p| ≤ 1 := by
  unfold rowWeight paritySign
  split_ifs <;> norm_num

def stripePair (isColumn : Bool) (i j : Fin 3) (p : ℕ × ℕ) : ℤ :=
  if isColumn then colWeight i p - colWeight j p else rowWeight i p - rowWeight j p

private theorem abs_weight_le_card (w : ℕ × ℕ → ℤ) (hw : ∀ p, |w p| ≤ 1)
    (S : Finset (ℕ × ℕ)) : |weight w S| ≤ (S.card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert p S hp ih =>
    calc
      |weight w (insert p S)| = |w p + weight w S| := by simp [weight, hp]
      _ ≤ |w p| + |weight w S| := abs_add_le _ _
      _ ≤ (S.card : ℤ) + 1 := by linarith [hw p]
      _ = ((insert p S).card : ℤ) := by simp [hp]

theorem abs_weight_stripe_pair (isColumn : Bool) (i j : Fin 3)
    (S : Finset (ℕ × ℕ)) : |weight (stripePair isColumn i j) S| ≤ (S.card : ℤ) := by
  apply abs_weight_le_card
  intro p
  cases isColumn with
  | false => exact abs_row_sub i j p
  | true => exact abs_row_sub i j p.swap

theorem abs_weight_stripe (isColumn : Bool) (i : Fin 3) (S : Finset (ℕ × ℕ)) :
    |weight (stripeDifference isColumn i) S| ≤ (S.card : ℤ) :=
  abs_weight_stripe_pair isColumn i 2 S

theorem abs_stripe_residual (isColumn : Bool) (i j : Fin 3)
    {K H : Finset (ℕ × ℕ)} (hK : K ⊆ H) :
    |weight (stripePair isColumn i j) H - weight (stripePair isColumn i j) K| ≤
      ((H \ K).card : ℤ) := by
  let w := stripePair isColumn i j
  have h : weight w (H \ K) + weight w K = weight w H := by
    unfold weight
    exact Finset.sum_sdiff hK
  have h' : weight w H - weight w K = weight w (H \ K) := by linarith
  change |weight w H - weight w K| ≤ _
  rw [h']
  exact abs_weight_stripe_pair isColumn i j (H \ K)

#print axioms abs_weight_stripe_pair
#print axioms abs_weight_stripe
#print axioms abs_stripe_residual
end PentominoSigned
