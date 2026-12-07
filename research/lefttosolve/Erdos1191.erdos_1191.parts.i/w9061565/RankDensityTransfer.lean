import Mathlib

namespace RankDensityTransfer

def width (D k : ℕ) : ℕ := (D+1)*(3*k+1)*4^(2*k)

theorem width_pos (D k : ℕ) : 0 < width D k := by unfold width; positivity

theorem width_rank {D k r : ℕ} (hr : r ≤ k) :
    D*(2*k+r+1)*4^(2*k+r) < width D k * 4^r := by
  unfold width
  rw [pow_add]
  have h1 : D*(2*k+r+1) ≤ D*(3*k+1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : D*(3*k+1) < (D+1)*(3*k+1) := by nlinarith
  have ht : D*(2*k+r+1) < (D+1)*(3*k+1) := h1.trans_lt h2
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ht (by positivity)) (by positivity)

private theorem width_step (D : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    width D (k+1) ≤ 32*width D k := by
  unfold width
  rw [show 2*(k+1)=2*k+2 by omega, pow_add]
  have hl : 3*(k+1)+1 ≤ 2*(3*k+1) := by omega
  have hm := Nat.mul_le_mul_left (D+1) hl
  have hn := Nat.mul_le_mul_right (4^(2*k)) hm
  norm_num
  nlinarith only [hn]

private theorem square_growth (k : ℕ) : (k+1)^2 ≤ 4^k := by
  have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have h4 : (2^k)^2 = (4:ℕ)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [← h4]
  exact Nat.pow_le_pow_left h 2

private theorem total_bound (D k b : ℕ) (hk : 6*(D+1) ≤ k)
    (h : b*(b-1) ≤ 2*(width D k*4^k)) : b ≤ 2*4^(2*k) := by
  have hcoef : 2*(D+1)*(3*k+1) ≤ 4^k := by
    calc
      2*(D+1)*(3*k+1) ≤ (k+1)^2 := by nlinarith [Nat.mul_le_mul_right (k+1) hk]
      _ ≤ 4^k := square_growth k
  have hscale : 2*(width D k*4^k) ≤ (4^(2*k))^2 := by
    unfold width
    calc
      2*((D+1)*(3*k+1)*4^(2*k)*4^k) =
        (2*(D+1)*(3*k+1))*(4^(2*k)*4^k) := by ring
      _ ≤ 4^k*(4^(2*k)*4^k) := Nat.mul_le_mul_right _ hcoef
      _ = (4^(2*k))^2 := by rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  have hp : 0 < (4:ℕ)^(2*k) := by positivity
  by_contra! hn
  have hb : 4^(2*k) < b := by omega
  have hbm : 4^(2*k) ≤ b-1 := by omega
  have ht : (4^(2*k))^2 < b*(b-1) := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_of_pos_right hb hp).trans_le (Nat.mul_le_mul_left _ hbm)
  omega

/-- A geometric sequence of exact finite inequalities suffices for every width.
The coefficient is deliberately an elementary integer independent of width. -/
theorem all_widths (D : ℕ) (num diff : ℕ → ℕ) (mono : Monotone diff)
    (upper : ∀ T, num T * (num T - 1) ≤ 2*T)
    (budget : ∀ k, (k+1)*4^(2*k) ≤
      4*num (width D k * 4^k) + 8*diff (width D k)) :
    ∃ N, ∀ W ≥ N, W ≤ 1536*(D+1)*diff W := by
  let K := max 15 (6*(D+1))
  have along : ∀ k ≥ K, width D k ≤ 48*(D+1)*diff (width D k) := by
    intro k hk
    have h15 : 15 ≤ k := (Nat.le_max_left _ _).trans hk
    have hd : 6*(D+1) ≤ k := (Nat.le_max_right _ _).trans hk
    let P := 4^(2*k)
    have hB : num (width D k*4^k) ≤ 2*P := total_bound D k _ hd (upper _)
    have hbc := budget k
    change (k+1)*P ≤ _ at hbc
    have hp : (k+1)*P ≤ 16*diff (width D k) := by
      nlinarith only [hbc,hB,Nat.mul_le_mul_right P (show 16 ≤ k+1 by omega)]
    have hm := Nat.mul_le_mul_left (3*(D+1)) hp
    unfold width
    change (D+1)*(3*k+1)*P ≤ _
    change 3*(D+1)*((k+1)*P) ≤ 3*(D+1)*(16*diff (width D k)) at hm
    change (D+1)*(3*k+1)*P ≤ 48*(D+1)*diff (width D k)
    nlinarith only [hm, Nat.zero_le ((D+1)*P)]
  have inc : StrictMono (width D) := by
    apply strictMono_nat_of_lt_succ
    intro k
    unfold width
    rw [show 2*(k+1)=2*k+2 by omega, pow_add]
    have hz : 0 < (D+1)*(4^(2*k)) := by positivity
    norm_num
    nlinarith [Nat.zero_le (D*k*4^(2*k)),Nat.zero_le (k*4^(2*k))]
  refine ⟨width D K, ?_⟩
  intro W hW
  have hex : ∃ j, W < width D j := ⟨W+1, (Nat.lt_succ_self W).trans_le (inc.id_le _)⟩
  let j := Nat.find hex
  have hj : W < width D j := Nat.find_spec hex
  have hjK : K < j := by
    by_contra! h
    exact (not_lt_of_ge (inc.monotone h)) (hW.trans_lt hj)
  obtain ⟨k, hkj⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [hkj] at hjK hj
  have hprior : width D k ≤ W := by
    by_contra! hx
    have hmin : j ≤ k := Nat.find_min' hex hx
    omega
  have hstep := width_step D (k := k) (by have := Nat.le_max_left 15 (6*(D+1)); omega)
  have hscale := along k (by omega)
  have hdiff := mono hprior
  nlinarith only [hj.le,hstep,hscale,Nat.mul_le_mul_left (1536*(D+1)) hdiff]

end RankDensityTransfer
