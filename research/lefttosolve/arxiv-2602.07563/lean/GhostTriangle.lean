import GhostRecurrenceLimit

noncomputable section

namespace WastlundGhostTriangle

open WastlundGhostRecurrenceLimit

/-- Assemble the exact division-free triangle used in upstream R1. The
physical data are the full ghost-volume coefficient F and the mixed one A.
Only the range-d endpoint with no enough smaller edges uses the top zero. -/
theorem assemble (k m n : ℕ) (hkm : k ≤ m) (z : ℂ) (F A : ℕ → ℕ → ℂ)
    (hbase : F 0 0 = 1)
    (zero : ∀ i, 1 ≤ i → i ≤ k → F i 0 = A i 0)
    (top : ∀ i, 1 ≤ i → i ≤ k → A i i = 0)
    (race : ∀ i, 1 ≤ i → i ≤ k → ∀ t, 0 < t → t ≤ i →
      ((m-i+t : ℕ) : ℂ) * F i t = A i (t-1) + ((m-i+t : ℕ) : ℂ) * A i t)
    (edge : ∀ i, 1 ≤ i → i ≤ k → ∀ t, t < i →
      ((n-k+i : ℕ) : ℂ)*A i t =
        ((n-k+i : ℕ) : ℂ)*F (i-1) t + ((t+1 : ℕ) : ℂ)*z*F i (t+1)) :
    ∃ L : ℕ → ℕ → ℂ, L 0 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
        (((m-j : ℕ) : ℂ)*((n-k+i : ℕ) : ℂ)-((i-j : ℕ) : ℂ)*z)*L i j =
          ((n-k+i : ℕ) : ℂ)*L (i-1) j +
            if j=0 then 0 else ((i-j+1 : ℕ) : ℂ)*((m-j : ℕ) : ℂ)*z*L i (j-1) +
              ((m-j : ℕ) : ℂ)*((n-k+i : ℕ) : ℂ)*L (i-1) (j-1)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((n-k+i : ℕ) : ℂ)*L i i=z*L i (i-1)+((n-k+i : ℕ) : ℂ)*L (i-1) (i-1)) ∧
      L k k = F k 0 := by
  refine ⟨fun i j => F i (i-j), by simpa using hbase, ?_, ?_, by simp⟩
  · intro i hi hik j hj
    dsimp only
    have ht : 0 < i-j := by omega
    have hti : i-j ≤ i := Nat.sub_le _ _
    have hr := race i hi hik (i-j) ht hti
    have hrs : m-i+(i-j)=m-j := by omega
    rw [hrs] at hr
    have hd : i-j-1 < i := by omega
    have hlow := edge i hi hik (i-j-1) hd
    have hs : i-j-1+1=i-j := by omega
    rw [hs] at hlow
    by_cases hj0 : j=0
    · subst j
      simp only [Nat.sub_zero, if_true, add_zero] at hr hlow ⊢
      rw [top i hi hik, mul_zero, add_zero] at hr
      exact exterior _ _ _ _ _ _ _ hr hlow
    · have hjp : 0 < j := Nat.pos_of_ne_zero hj0
      have hlt : i-j < i := by omega
      have hhigh := edge i hi hik (i-j) hlt
      have hcast : ((i-j+1 : ℕ) : ℂ) = ((i-j : ℕ) : ℂ)+1 := by simp only [Nat.cast_add, Nat.cast_one]
      rw [hcast] at hhigh
      have res := interior _ _ _ _ _ _ _ _ _ _ hr hlow hhigh
      have idx₁ : i-1-j = i-j-1 := by omega
      have idx₂ : i-(j-1)=i-j+1 := by omega
      have idx₃ : i-1-(j-1)=i-j := by omega
      simpa only [if_neg hj0, idx₁, idx₂, idx₃, hcast] using res
  · intro i hi hik
    dsimp only
    rw [Nat.sub_self, zero i hi hik, Nat.sub_self]
    have he := edge i hi hik 0 (by omega)
    have hidx : i-(i-1)=1 := by omega
    rw [hidx]
    simpa [add_comm] using he

end WastlundGhostTriangle
