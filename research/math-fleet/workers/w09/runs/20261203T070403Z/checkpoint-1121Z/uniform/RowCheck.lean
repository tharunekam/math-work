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
  simpa only [read,getElem?_pos (scan b w prev b).values i hi,
    getElem?_pos next i hj,Option.getD_some] using hv

end MO121687.GridDP.Fast

namespace MO121687.FiniteGrid
open MO121687.TopBox MO121687.GridDP

def recordGrid (r : Record) (d : ℕ) : Grid :=
  fun i j => (weight r.us i : ℤ)*weight r.vs j*cachedGap r.g d (r.a+i) (r.c+j)

/-- The boundary of the last certified row proves the record's executable
check without reducing its previous rows during elaboration. -/
theorem coreCheck_of_last (r : Record) (d : ℕ) (hp : r.pointwise = false)
    (last : Array ℤ) (hr : Fast.rows r.w (recordGrid r d) r.h = last)
    (hs : 0 ≤ Fast.read last r.w) : coreCheck r d = true := by
  simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
  exact Fast.check_of_last _ _ _ _ hr hs

end MO121687.FiniteGrid
