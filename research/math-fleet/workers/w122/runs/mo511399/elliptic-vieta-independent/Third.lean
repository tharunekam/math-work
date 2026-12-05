import Descent

namespace MO511399.Third
open Vieta Recurrence Descent

theorem growth {k : Int} (hk : 0 < k) (n : Nat) :
    0 ≤ slope k n ∧ slope k n < slope k (n+1) := by
  induction n with
  | zero => simp [initial_one, initial_zero]
  | succ n ih =>
    have h₀ : 0 ≤ slope k (n+1) := by omega
    have h₁ := Int.mul_nonneg (Int.le_of_lt hk) h₀
    have h₂ := recurrence k n
    exact ⟨h₀,by grind⟩

theorem monotone_slope {k : Int} (hk : 0 < k) {m n : Nat} (h : m ≤ n) :
    slope k m ≤ slope k n := by
  induction n with
  | zero => simp [show m=0 by omega]
  | succ n ih =>
    by_cases h' : m ≤ n
    · have d := ih h'
      have e := growth hk n
      omega
    · simp [show m=n+1 by omega]

theorem index_order {k : Int} (hk : 0 < k) {m n : Nat} (h : slope k m < slope k n) :
    m < n := by
  by_cases d : n ≤ m
  · have e := monotone_slope hk d
    omega
  · omega

theorem low_slopes (k : Int) :
    slope k 2 = k+4 ∧ slope k 3 = (k+3)^2 := by
  have s := recurrence k 0
  have t := recurrence k 1
  rw [initial_zero, initial_one] at s
  rw [initial_one] at t
  grind

theorem four_one : slope 1 4 = 45 := by decide

theorem large_k_bound {a b c k : Int} (ha : 1 ≤ a) (hb : 6 ≤ b)
    (hc : 25 ≤ c) (hk : 2 ≤ k) : 8*(k*(a+b+c)+8) < k^2*a*b*c := by
  have bc := Int.mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ c by omega)
  have a₁ := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ 2*b*c-8 by grind)
  have b₁ := Int.mul_nonneg (show 0 ≤ b-6 by omega) (show 0 ≤ 2*c-8 by omega)
  have abc := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ b by omega)) (show 0 ≤ c by omega)
  have k₁ := Int.mul_nonneg (show 0 ≤ k-2 by omega) abc
  have low : 44 ≤ k*a*b*c - 8*(a+b+c) := by grind
  have k₂ := Int.mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ k*a*b*c - 8*(a+b+c) by omega)
  grind

theorem one_bound {a b c : Int} (ha : 1 ≤ a) (hb : 16 ≤ b) (hc : 45 ≤ c) :
    8*(a+b+c+8) < a*b*c := by
  have bc := Int.mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ c by omega)
  have a₁ := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b*c-8 by grind)
  have b₁ := Int.mul_nonneg (show 0 ≤ b-16 by omega) (show 0 ≤ c-8 by omega)
  grind

theorem integral_third {a b c k n : Int} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hk : 0 < k) (hp : primitive a b c)
    (h : delta a b c = k*a*b*c) (hn : 0 < n)
    (h₃ : n*k^2*a*b*c = 8*(k*(a+b+c)+8)) :
    k=1 ∧ a=1 ∧ b=5 ∧ c=16 ∧ n=3 := by
  obtain ⟨i,j,l,hi,hj,hl,hs,_⟩ := indexed_descent ha (by omega) (by omega) hp h
  have hip : 0<i := by
    by_cases i0 : i=0
    · rw [i0,initial_zero] at hi
      omega
    · omega
  have hij := index_order hk (show slope k i < slope k j by omega)
  have hjl := index_order hk (show slope k j < slope k l by omega)
  have hsum : i+j=l := by unfold additive at hs; omega
  have bj := monotone_slope hk (show 2≤j by omega)
  have cl := monotone_slope hk (show 3≤l by omega)
  rw [(low_slopes k).1, hj] at bj
  rw [(low_slopes k).2, hl] at cl
  have pos := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.pow_pos (m := 2) hk) ha) (show 0<b by omega)) (show 0<c by omega)
  have n₁ := Int.mul_nonneg (show 0 ≤ n-1 by omega) (Int.le_of_lt pos)
  by_cases case₁ : k=1
  · subst k
    by_cases j₂ : j=2
    · have i₁ : i=1 := by omega
      have l₃ : l=3 := by omega
      rw [i₁,initial_one] at hi
      rw [j₂,(low_slopes 1).1] at hj
      rw [l₃,(low_slopes 1).2] at hl
      grind
    · have bmin := monotone_slope (k := 1) (by decide) (show 3≤j by omega)
      have cmin := monotone_slope (k := 1) (by decide) (show 4≤l by omega)
      rw [hj, (low_slopes 1).2] at bmin
      rw [hl, four_one] at cmin
      have out := one_bound (show 1≤a by omega) (show 16≤b by grind) cmin
      grind
  · have k₂ : 2≤k := by omega
    have t := Int.mul_nonneg (show 0≤k-2 by omega) (show 0≤k+8 by omega)
    have out := large_k_bound (show 1≤a by omega) (show 6≤b by omega) (show 25≤c by grind) k₂
    grind

#print axioms integral_third
end MO511399.Third
