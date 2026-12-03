import GridDP

/-! Directly verified row scan for fast computation of an upper-set minimum. -/

namespace MO121687.GridDP.Fast

open MO121687.TopOrder
open Finset

def read (a : Array ℤ) (j : ℕ) := a[j]?.getD 0

structure State where
  cost : ℤ
  values : Array ℤ

/-- Column k in the state uses the reversed column index b-k. -/
def scan (b : ℕ) (w : ℕ → ℤ) (prev : Array ℤ) : ℕ → State
  | 0 => ⟨0,#[read prev 0]⟩
  | k+1 =>
    let st := scan b w prev k
    let cost := st.cost + w (b-1-k)
    ⟨cost,st.values.push (min (read st.values k) (read prev (k+1)+cost))⟩

theorem scan_size (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) (k : ℕ) :
    (scan b w p k).values.size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih]

theorem scan_stable (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) {i k : ℕ} (h : i ≤ k) :
    read (scan b w p k).values i = read (scan b w p i).values i := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    simp only [scan,read,Array.getElem?_push,scan_size,show i ≠ k+1 by omega,ite_false]
    exact ih

theorem scan_last (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) (k : ℕ) :
    read (scan b w p (k+1)).values (k+1) =
      min (read (scan b w p k).values k)
        (read p (k+1)+(scan b w p (k+1)).cost) := by
  simp only [scan,read,Array.getElem?_push,scan_size,ite_true,Option.getD_some]

theorem suffix_end (b : ℕ) (w : Grid) (i : ℕ) : suffix b w i b = 0 := by
  unfold suffix
  apply sum_eq_zero
  intro j hj
  simp [Nat.not_le.mpr (mem_range.mp hj)]

theorem suffix_adj (b : ℕ) (w : Grid) (i j : ℕ) (hj : j < b) :
    suffix b w i j = suffix b w i (j+1)+w i j := by
  unfold suffix
  have hone : (∑ k ∈ range b, if j=k then w i k else 0) = w i j := by simp [hj]
  rw [← hone, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases he : j=k
  · subst k; simp
  · by_cases h : j ≤ k
    · have h' : j+1 ≤ k := by omega
      simp [h,h',he]
    · have h' : ¬j+1 ≤ k := by omega
      simp [h,h',he]

theorem scan_cost (b : ℕ) (w : Grid) (p : Array ℤ) (i : ℕ) {k : ℕ} (hk : k ≤ b) :
    (scan b (w i) p k).cost = suffix b w i (b-k) := by
  induction k with
  | zero => simp [scan,suffix_end]
  | succ k ih =>
    change (scan b (w i) p k).cost + w i (b-1-k) = _
    rw [ih (by omega), suffix_adj b w i (b-(k+1)) (by omega)]
    rw [show b-(k+1)+1=b-k by omega,show b-1-k=b-(k+1) by omega]

def rows (b : ℕ) (w : Grid) : ℕ → Array ℤ
  | 0 => Array.replicate (b+1) 0
  | i+1 => (scan b (w i) (rows b w i) b).values

/-- Only the final lower bound needs to be tested. -/
def check (a b : ℕ) (w : Grid) : Bool := decide (0 ≤ read (rows b w a) b)

theorem valid_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    Valid a b w (fun i j => read (rows b w i) (b-j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simp [rows,read,show b-j < b+1 by omega]
  · intro i _ j hj
    have hj' := mem_range.mp hj
    let k := b-(j+1)
    have he : b-j = k+1 := by dsimp [k]; omega
    change read (scan b (w i) (rows b w i) b).values (b-j) ≤
      read (scan b (w i) (rows b w i) b).values (b-(j+1))
    rw [he,scan_stable _ _ _ (show k+1 ≤ b by omega),scan_last,
      scan_stable _ _ _ (show b-(j+1) ≤ b by omega)]
    exact min_le_left _ _
  · intro i _ j hj
    have hle : j ≤ b := mem_range_succ_iff.mp hj
    change read (scan b (w i) (rows b w i) b).values (b-j) ≤
      read (rows b w i) (b-j) + suffix b w i j
    rw [scan_stable _ _ _ (Nat.sub_le _ _)]
    rcases hj' : b-j with _ | k
    · have je : j = b := by omega
      simp [scan,read,je,suffix_end]
    · rw [scan_last,scan_cost _ _ _ _ (by omega)]
      rw [show b-(k+1)=j by omega]
      exact min_le_right _ _
  · simpa [Nat.sub_zero] using (of_decide_eq_true h : 0 ≤ read (rows b w a) b)

theorem upperMass_rat_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (range a ×ˢ range b) (fun z => (w z.1 z.2 : ℚ)) := by
  intro t hts ht
  have hh : 0 ≤ ∑ z ∈ t, w z.1 z.2 := upperMass_of_valid (valid_of_check h) t hts ht
  change 0 ≤ ∑ z ∈ t, (w z.1 z.2 : ℚ)
  exact_mod_cast hh

end MO121687.GridDP.Fast
