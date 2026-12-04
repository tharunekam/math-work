import Mathlib

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

/-- Number of binary masks on n coordinates with at most k active coordinates. -/
def volume (n k : ℕ) : ℕ := ∑ i ∈ range (k+1), n.choose i

/-- The finite Hamming ball on an arbitrary coordinate set. -/
def maskBall {α : Type*} (u : Finset α) (k : ℕ) : Finset (Finset α) :=
  (range (k+1)).disjiUnion (fun i => u.powersetCard i)
    (u.pairwise_disjoint_powersetCard.set_pairwise _)

set_option backward.isDefEq.respectTransparency false in
theorem mem_maskBall {α : Type*} {u t : Finset α} {k : ℕ} :
    t ∈ maskBall u k ↔ t ⊆ u ∧ t.card ≤ k := by
  classical
  unfold maskBall
  rw [mem_disjiUnion]
  simp only [mem_range, mem_powersetCard]
  constructor
  · rintro ⟨i, hi, hu, eq⟩
    exact ⟨hu, by omega⟩
  · rintro ⟨hu, hc⟩
    exact ⟨t.card, by omega, hu, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem card_maskBall {α : Type*} (u : Finset α) (k : ℕ) :
    (maskBall u k).card = volume u.card k := by
  unfold maskBall volume
  rw [Finset.card_disjiUnion]
  exact sum_congr rfl fun i _ => Finset.card_powersetCard i u

lemma volume_succ (w k : ℕ) :
    volume w (k+1) = volume w k + w.choose (k+1) := by
  simp only [volume, Finset.sum_range_succ]

lemma volume_zero (w : ℕ) : volume w 0 = 1 := by simp [volume]

/-- Pascal's recursion for finite Hamming balls. -/
lemma volume_succ_succ (w k : ℕ) :
    volume (w+1) (k+1) = volume w k + volume w (k+1) := by
  induction k with
  | zero => simp [volume_succ, volume_zero]; omega
  | succ k ih =>
    rw [volume_succ (w+1), ih, Nat.choose_succ_succ w (k+1), volume_succ w (k+1)]
    rw [volume_succ w k]
    have recurrence := volume_succ w k
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- Natural-number ratio bound. With d*(k+1)≤w-k, stepping down one
    Hamming-ball radius loses a factor of at least d. -/
theorem volume_ratio (w k d : ℕ) (hd : d*(k+1) ≤ w-k) :
    d * volume w k ≤ volume w (k+1) := by
  have term (i : ℕ) (hi : i ∈ range (k+1)) : d*w.choose i ≤ w.choose (i+1) := by
    have hik : i ≤ k := by simpa using hi
    have step : d*(i+1) ≤ w-i := calc
      _ ≤ d*(k+1) := Nat.mul_le_mul_left d (by omega)
      _ ≤ w-i := by omega
    apply (Nat.mul_le_mul_right_iff (k := i+1) (by omega)).mp
    calc
      d*w.choose i*(i+1) = w.choose i*(d*(i+1)) := by ring
      _ ≤ w.choose i*(w-i) := Nat.mul_le_mul_left _ step
      _ = w.choose (i+1)*(i+1) := (Nat.choose_succ_right_eq w i).symm
  unfold volume
  rw [Finset.mul_sum, Finset.sum_range_succ' (f := fun i => w.choose i) (k+1)]
  exact (Finset.sum_le_sum term).trans (Nat.le_add_right _ _)

/-- A multiple-radius version of the ratio estimate. -/
theorem volume_ratio_iterate (w k d r : ℕ) (hd : d*k ≤ w-k+1) (hr : r ≤ k)
    (hk : k ≤ w) : d^r * volume w (k-r) ≤ volume w k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have rr : r ≤ k := by omega
    have step : k-r = k-(r+1)+1 := by omega
    have hratio : d*(k-(r+1)+1) ≤ w-(k-(r+1)) := calc
      _ ≤ d*k := Nat.mul_le_mul_left _ (by omega)
      _ ≤ w-(k-(r+1)) := by omega
    calc
      d^(r+1)*volume w (k-(r+1)) = d^r*(d*volume w (k-(r+1))) := by ring
      _ ≤ d^r*volume w (k-(r+1)+1) := Nat.mul_le_mul_left _ (volume_ratio _ _ _ hratio)
      _ = d^r*volume w (k-r) := by rw [← step]
      _ ≤ volume w k := ih rr

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.card_maskBall
#print axioms IndependentCoins489584.Bins.volume_succ_succ
#print axioms IndependentCoins489584.Bins.volume_ratio
#print axioms IndependentCoins489584.Bins.volume_ratio_iterate
