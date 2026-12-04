module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic

/-! Uncompiled deterministic core of the growing-window count. The analytic
CRT and asymptotic estimates remain in the ordinary proof. -/
@[expose] public section
namespace W13GrowingWindow

theorem strict_attainment_window {n r J k : ℕ}
    (hn : 2*J < n) (hk : k ≤ J) (hnr : n=r+k)
    (heq : r+r.divisors.card=n+2)
    (hrec : ∀ m, m<r → m+m.divisors.card < r+r.divisors.card)
    {i : ℕ} (hi : i<J) :
    (n-(J+1+i)).divisors.card ≤ J+1+i+1 := by
  have hm := hrec (n-(J+1+i)) (by omega)
  omega

/-- A window of J shifts bounds the total of distinct marked-prime
counts, once each count has a certified 2^count divisor lower bound. -/
theorem window_hit_budget {n J L : ℕ} (counts : ℕ → ℕ)
    (hn : 2*J<n)
    (hgood : ∀ j, 0<j → j<n → (n-j).divisors.card ≤ j+2)
    (hc : ∀ i, i<J → 2^(counts i) ≤ (n-(J+1+i)).divisors.card)
    (hL : 2*J+2 < 2^(L+1)) :
    ∑ i ∈ Finset.range J, counts i ≤ J*L := by
  calc
    ∑ i ∈ Finset.range J, counts i ≤ ∑ _i ∈ Finset.range J, L := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hb := hgood (J+1+i) (by omega) (by omega)
      have hd := hc i hi'
      by_contra! hh
      have hp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (show L+1≤counts i by omega)
      omega
    _ = J*L := by simp

#print axioms strict_attainment_window
#print axioms window_hit_budget

end W13GrowingWindow
