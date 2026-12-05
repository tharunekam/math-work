import W96PeakBudget
import W96PeakHardy

/-! Exact integer capacity for a prefix followed by quadrupling shells. -/

namespace W96PeakQuad

open Finset W96PeakBudget W96PeakHardy

def count (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· ≤ x)).card

theorem count_mono (S : Finset ℕ) : Monotone (count S) := by
  intro x y hxy
  apply card_le_card
  intro z hz
  obtain ⟨hz,hle⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hle.trans hxy⟩

theorem count_zero {S : Finset ℕ} (pos : 0 ∉ S) : count S 0=0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a ha hle
  have : a=0 := by omega
  exact pos (this ▸ ha)

theorem count_sq {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {x : ℕ} (hx : 0<x) : count S x ^ 2 ≤ 4*x := by
  classical
  have eqn (dec : DecidablePred (fun a : ℕ => a ∈ (S : Set ℕ))) :
      (@Finset.filter ℕ (fun a => a ∈ (S : Set ℕ)) dec (Icc 1 x)).card = count S x := by
    unfold count
    apply congrArg Finset.card
    ext a
    simp only [mem_filter, mem_Icc, mem_coe]
    constructor
    · rintro ⟨⟨_,hi⟩,ha⟩
      exact ⟨ha,hi⟩
    · rintro ⟨ha,hi⟩
      have ne : a ≠ 0 := fun e => pos (e ▸ ha)
      exact ⟨⟨by omega,hi⟩,ha⟩
  have bound := OMA.SidonQuantitative.sidonCount_mul_pred_le sid x
  simp only [eqn] at bound
  rcases lt_or_ge (count S x) 2 with h | h
  · calc
      count S x ^ 2 ≤ (1:ℕ)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 1 := rfl
      _ ≤ 4*x := by omega
  · have small : count S x ≤ 2 * (count S x-1) := by omega
    have twice := Nat.mul_le_mul_left (count S x) small
    nlinarith only [bound,twice]

def quadCut (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => H*4^k

theorem quadCut_strictMono {H : ℕ} (hH : 0<H) : StrictMono (quadCut H) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simpa [quadCut] using hH
  | succ k =>
    simp only [quadCut, pow_succ]
    have : 0 < H*4^k := by positivity
    nlinarith only [this]

def increment (S : Finset ℕ) (H k : ℕ) := count S (H*4^k) - count S (H*4^(k-1))

private theorem step_mono (S : Finset ℕ) (H k : ℕ) : count S (H*4^k) ≤ count S (H*4^(k+1)) := by
  apply count_mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem increments_sum (S : Finset ℕ) (H K : ℕ) :
    (∑ i ∈ range K, increment S H (i+1)) + count S H = count S (H*4^K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have last : increment S H (k+1) = count S (H*4^(k+1)) - count S (H*4^k) := by
      simp only [increment, Nat.add_one_sub_one]
    rw [sum_range_succ,last]
    have he := step_mono S H k
    omega

private theorem pair_bound (h : ℕ) : 2*h.choose 2 ≤ h^2 := by
  cases h with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right, Nat.add_one_sub_one] at he
    nlinarith [Nat.zero_le k]

/-- An exact division-free integer version of the triangular budget, with
weights in powers of four and the peak contributing its own square. -/
theorem capacity {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {H h : ℕ} (hH : 0<H) (hh : 0<h) (K : ℕ) :
    h^2 * (4^K * (count S H)^2 + mass (increment S H) K) ≤
      (4^K*(H+h)) * (h * count S (H*4^K) + h^2) := by
  let cut := quadCut H
  let w (i : ℕ) := 4^(K-i)
  have bound (i : ℕ) (hi : i ∈ range (K+1)) :
      w i*(cut (i+1)-cut i + h-1) ≤ (4^K)*(H+h) := by
    have max : i≤K := by have := mem_range.mp hi; omega
    have hw : w i ≤ 4^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K i)
    have prod : w i * 4^i = 4^K := by
      change (4:ℕ)^(K-i) * 4^i = 4^K
      rw [←pow_add,Nat.sub_add_cancel max]
    have width : cut (i+1)-cut i + h-1 ≤ H*4^i+h := by
      change H*4^i-quadCut H i + h-1 ≤ _
      omega
    calc
      _ ≤ w i*(H*4^i+h) := Nat.mul_le_mul_left _ width
      _ = H*(w i*4^i)+w i*h := by ring
      _ ≤ H*4^K+4^K*h := by rw [prod]; gcongr
      _ = _ := by ring
  let g (i : ℕ) := count S (cut (i+1)) - count S (cut i)
  have g0 : g 0 = count S H := by simp [g,cut,quadCut,count_zero pos]
  have gs (i : ℕ) : g (i+1) = increment S H (i+1) := by
    simp [g,increment,cut,quadCut]
  have total : (∑ i ∈ range (K+1), g i) = count S (H*4^K) := by
    rw [sum_range_succ',g0]
    simpa only [gs] using increments_sum S H K
  have energy : (∑ i ∈ range (K+1), w i*(h*g i)^2) =
      h^2*(4^K*(count S H)^2+mass (increment S H) K) := by
    rw [sum_range_succ',g0,mass_eq_sum, Nat.mul_add, mul_sum]
    simp only [w, Nat.sub_zero, gs, mul_pow]
    rw [add_comm]
    congr 1
    · ring
    · apply sum_congr rfl
      intro i hi
      ring
  have raw := cutoff_population_budget S sid (range (K+1)) cut w
    (quadCut_strictMono hH) h (4^K*(H+h)) hh bound
  change (∑ i ∈ range (K+1), w i*(h*g i)^2) ≤
    (4^K*(H+h))*(h*(∑ i ∈ range (K+1), g i)+2*h.choose 2) at raw
  rw [energy,total] at raw
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pair_bound h) _))

end W96PeakQuad
