import Mathlib

namespace FleetHelpers.BlankPairInduction

/-- The threshold on m+4 vertices. -/
def threshold : ℕ → ℤ
  | 0 => 5
  | m + 1 => threshold m + (m : ℤ) + 3

theorem twiceThreshold (m : ℕ) :
    2 * threshold m = ((m : ℤ) + 3) * ((m : ℤ) + 2) + 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [threshold]
    push_cast
    nlinarith

/-- The deletion inequality has an integral gap of one. -/
theorem deletionStep {m : ℕ} {j : ℤ}
    (h : ((m : ℤ) + 5) * threshold m ≤ ((m : ℤ) + 3) * j + 3) :
    threshold (m + 1) ≤ j := by
  by_contra! hsmall
  have delta : 0 ≤ threshold m + (m : ℤ) + 2 - j := by
    rw [threshold] at hsmall
    omega
  have prod := mul_nonneg (show 0 ≤ (m : ℤ) + 3 by positivity) delta
  nlinarith [twiceThreshold m]

theorem hereditaryLower {T : ℕ → Type*} (score : (m : ℕ) → T m → ℤ)
    (del : {m : ℕ} → T (m+1) → Fin (m+5) → T m)
    (base : ∀ x, 5 ≤ score 0 x)
    (transfer : ∀ (m : ℕ) (x : T (m+1)),
      (∑ i : Fin (m+5), score m (del x i)) ≤ ((m : ℤ)+3)*score (m+1) x+3)
    (m : ℕ) (x : T m) : threshold m ≤ score m x := by
  induction m with
  | zero => exact base x
  | succ m ih =>
    apply deletionStep
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+5))))
      (fun i _ => ih (del x i))
    calc
      ((m : ℤ)+5)*threshold m = ∑ _ : Fin (m+5), threshold m := by simp
      _ ≤ _ := h
      _ ≤ _ := transfer m x

theorem thresholdChoose (m : ℕ) :
    threshold m = (((m + 3).choose 2 : ℕ) : ℤ) + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change threshold m + (m : ℤ) + 3 = (((m + 3 + 1).choose (1 + 1) : ℕ) : ℤ) + 2
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

theorem lowRows {V : Type*} [DecidableEq V] (low marked : Finset V) (holes : ℕ)
    (budget : marked.card ≤ holes) (safe : (low \ marked).card ≤ 3) :
    low.card ≤ holes + 3 := by
  have h := Finset.card_sdiff_add_card_inter low marked
  have sub : (low ∩ marked).card ≤ marked.card := Finset.card_le_card Finset.inter_subset_right
  omega

theorem sumBound {n j h a m₀ m₁ mNear mFull localSum : ℤ}
    (score : j=h+a+m₀-mFull)
    (holes : m₀+m₁≤h+3) (near : 0 ≤ mNear) (full : 0 ≤ mFull)
    (sumId : localSum=(n-3)*h+(n-2)*a+(n-1)*m₀+m₁-(n-1)*mFull-mNear) :
    localSum≤(n-2)*j+3 := by
  rw [score, sumId]
  nlinarith

end FleetHelpers.BlankPairInduction
