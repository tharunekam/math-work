import CoreResult

namespace MO121687.GridDP.Fast

/-- Compose a single checked row, without normalizing earlier dynamic rows. -/
theorem checkedStep (b : ℕ) (w : Grid) (i : ℕ) (prev next : Array ℤ)
    (hprev : rows b w i = prev) (hnext : (scan b (w i) prev b).values = next) :
    rows b w (i+1) = next := by
  change (scan b (w i) (rows b w i) b).values = next
  rw [hprev,hnext]

theorem check_of_last (a b : ℕ) (w : Grid) (last : Array ℤ)
    (heq : rows b w a = last) (hpos : 0 ≤ read last b) : check a b w = true := by
  unfold check
  rw [heq]
  exact decide_eq_true hpos

/-- Local cell equations for an externally suggested row. Values in both arrays
use reversed column order. Verification is linear in the width. -/
def CellRow (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ) : Prop :=
  next.size = b+1 ∧ read q 0 = 0 ∧ read next 0 = read prev 0 ∧
  ∀ k ∈ Finset.range b,
    read q (k+1) = read q k + w (b-1-k) ∧
    read next (k+1) = min (read next k) (read prev (k+1) + read q (k+1))

instance (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ) : Decidable (CellRow b w prev next q) := by
  unfold CellRow
  infer_instance

theorem scan_eq_of_cellRow (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ)
    (h : CellRow b w prev next q) : (scan b w prev b).values = next := by
  obtain ⟨hs,hq0,hp0,hsteps⟩ := h
  have aux : ∀ k ≤ b, (scan b w prev k).cost = read q k ∧
      read (scan b w prev k).values k = read next k := by
    intro k hk
    induction k with
    | zero => exact ⟨hq0.symm,by simpa [scan,read] using hp0.symm⟩
    | succ k ih =>
      obtain ⟨hc,hv⟩ := ih (by omega)
      obtain ⟨hcost,hval⟩ := hsteps k (Finset.mem_range.mpr (by omega))
      have hc' : (scan b w prev (k+1)).cost = read q (k+1) := by
        change (scan b w prev k).cost + w (b-1-k) = _
        rw [hc,hcost]
      exact ⟨hc',by rw [scan_last,hv,hc',hval]⟩
  apply Array.ext (by rw [scan_size,hs])
  intro i hi hj
  have hi' : i ≤ b := by have := scan_size b w prev b; omega
  have hv := (scan_stable b w prev hi').trans (aux i hi').2
  simpa only [read,Array.getElem?_pos _ _ hi,Array.getElem?_pos _ _ hj,Option.getD_some] using hv

end MO121687.GridDP.Fast
