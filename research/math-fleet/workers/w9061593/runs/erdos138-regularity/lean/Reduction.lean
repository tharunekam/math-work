import FromInverse
import GoodThree

namespace E138Regularity

theorem all_orders
    (quadratic : ∀ k, 4 ≤ k → order k = 3 → IntervalInverseAt k 2)
    (higher : ∀ k d, 3 ≤ d → d+1 = order k → d+2 ≤ k → IntervalInverseAt k d)
    (k : ℕ) (hk : 3 ≤ k) (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(k+9)))))), Good k (W.colour χ) W.len := by
  by_cases h3 : k = 3
  · subst k
    exact good_three χ
  have hk4 : 4 ≤ k := by omega
  have range : 3 ≤ order k ∧ order k + 1 ≤ k := by
    unfold order
    split_ifs with h
    · obtain ⟨u,hu⟩ := h
      omega
    · omega
  by_cases h : order k = 3
  · exact uniform_of_interval_inverse hk h (by omega) (quadratic k hk4 h) χ
  let d := order k-1
  have hs : d+1 = order k := by dsimp [d]; omega
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hdk : d+2 ≤ k := by omega
  exact uniform_of_interval_inverse hk hs.symm hdk (higher k d hd hs hdk) χ

end E138Regularity
