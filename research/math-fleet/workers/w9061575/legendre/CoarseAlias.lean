import CoarseData

namespace A257926Finite
abbrev primePrefix := CoarseView.primePrefix
theorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n :=
  CoarseView.primePrefix_correct h
end A257926Finite
