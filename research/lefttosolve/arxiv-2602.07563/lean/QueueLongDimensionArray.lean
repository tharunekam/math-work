import QueueLongDimension

noncomputable section
namespace WastlundQueueLongDimensionArray

/-- The division-free H3 array conclusion on every long rectangle.
The input uses the literal two recurrence equations from the H3 proposal. -/
theorem nonzero (k m n : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hlong : 324000000*k^3 ≤ (max m n)^2) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k)
    (L : ℕ → ℕ → ℂ) (h0 : L 0 0 = 1)
    (ho : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
      (((m-j:ℕ):ℂ)*((n-k+i:ℕ):ℂ)-((i-j:ℕ):ℂ)*z)*L i j =
        ((n-k+i:ℕ):ℂ)*L (i-1) j +
          if j=0 then 0 else ((i-j+1:ℕ):ℂ)*((m-j:ℕ):ℂ)*z*L i (j-1)+
            ((m-j:ℕ):ℂ)*((n-k+i:ℕ):ℂ)*L (i-1) (j-1))
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((n-k+i:ℕ):ℂ)*L i i=z*L i (i-1)+((n-k+i:ℕ):ℂ)*L (i-1) (i-1)) :
    L k k ≠ 0 := by
  rw [←WastlundTriangleEvaluator.agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl,
    WastlundGhostPhysicalEvaluation.endpoint hk hm hn z hz]
  exact WastlundQueueLongDimension.integral_nat hk hm hn hlong z hz

end WastlundQueueLongDimensionArray
