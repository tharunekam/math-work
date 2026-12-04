import QueueAntidiagonalRow
import QueueHoldingStages

noncomputable section
namespace WastlundQueueAntidiagonalStages

open WastlundQueueHoldingProducts WastlundQueueAntidiagonalRow WastlundQueueOccupationRow

/-- The original scale of population one in every successive stage. -/
def minimumScale (m n k i : ℕ) : ℝ := mark (m-i) 0 (rowScale m n k i)

def factors (m n k : ℕ) : ℕ → List ℝ
  | 0 => []
  | i+1 => minimumScale m n k (i+1) :: factors m n k i

def remaining (m n k : ℕ) : ℕ → ℕ → List Atom
  | 0 => stagePaths m n k 0
  | i+1 => fun r =>
      let nu := m-(i+1)
      let c := rowScale m n k (i+1)
      peel (mark nu 0 c) (mark nu (r-1) c) (row (i+1) nu c (remaining m n k i) r)

theorem row_scale_pos {m n k i : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) (hi : 0 < i) :
    0 < rowScale m n k i := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (hk.trans_le hm)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans_le hn)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hh : (0 : ℝ) < ((n-k+i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (div_pos (mul_pos hm' hn') hk') hh

theorem mark_pos (nu j : ℕ) {c : ℝ} (hc : 0 < c) : 0 < mark nu j c := by
  unfold mark
  exact mul_pos (div_pos (by positivity) (base_pos nu j)) hc

theorem outside_row {n r : ℕ} (hr : n < r) (nu : ℕ) (c : ℝ) (e : ℕ → List Atom) :
    row n nu c e r = [] := by
  cases r with
  | zero => omega
  | succ r =>
    have h : n-r=0 := Nat.sub_eq_zero_of_le (by omega)
    simp [row,h,down,push]

private theorem descend_linear (nu : ℕ) (t A : ℂ) (e : ℕ → ℂ) (len r : ℕ) :
    descend nu t (fun q => A*e q) len r = A*descend nu t e len r := by
  induction len generalizing r with
  | zero => simp [descend]
  | succ len ih => rw [descend,descend,ih]; ring

theorem row_linear (n nu : ℕ) (c : ℝ) (u A : ℂ) (e f : ℕ → List Atom)
    (he : ∀ q, eval u (e q) = A*eval u (f q)) (r : ℕ) :
    eval u (row n nu c e r) = A*eval u (row n nu c f r) := by
  rw [eval_row,eval_row]
  have hfun : (fun q => eval u (e q)) = (fun q => A*eval u (f q)) := funext he
  rw [hfun]
  cases r <;> simp only [endpoint,occupations,descend_linear] <;> ring

theorem peel_nil (b a : ℝ) : peel b a [] = [] := by
  by_cases h : a=b <;> simp [peel,h,tails,push]

theorem actual_row_split {m n k i : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (u : ℂ) (hs : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 1-(a : ℂ)*u ≠ 0)
    (e : ℕ → List Atom) (r : ℕ) :
    let nu := m-(i+1)
    let c := rowScale m n k (i+1)
    let ps := row (i+1) nu c e r
    eval u ps = holding (mark nu 0 c) u * eval u (peel (mark nu 0 c) (mark nu (r-1) c) ps) := by
  dsimp only
  by_cases hr : r ≤ i+1
  · have ha := actual_mark hm hn hi (show r-1 < i+1 by omega)
    have hb := actual_mark hm hn hi (show 0 < i+1 by omega)
    exact eval_peel (mark_pos _ _ (row_scale_pos hk hm hn (by omega))) u
      (hs _ ha.1 ha.2) (hs _ hb.1 hb.2) _ (row_head _ _ _ _ r)
  · rw [outside_row (by omega),peel_nil]
    simp [eval]

/-- Finite constructive factorization, at every survivor endpoint and every prefix. -/
theorem stage_factor {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (u : ℂ) (hs : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 1-(a : ℂ)*u ≠ 0)
    (i : ℕ) (hi : i ≤ k) (r : ℕ) :
    eval u (stagePaths m n k i r) = product u (factors m n k i) * eval u (remaining m n k i r) := by
  induction i generalizing r with
  | zero => simp [factors,remaining,product]
  | succ i ih =>
    rw [stagePaths, remaining,factors,product]
    have hl := row_linear (i+1) (m-(i+1)) (rowScale m n k (i+1)) u
      (product u (factors m n k i)) (stagePaths m n k i) (remaining m n k i)
      (fun q => ih (by omega) q) r
    rw [hl,actual_row_split hk hm hn hi u hs (remaining m n k i) r]
    unfold minimumScale
    ring

end WastlundQueueAntidiagonalStages
