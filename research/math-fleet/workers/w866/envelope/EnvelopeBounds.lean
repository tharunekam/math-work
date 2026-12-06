import CropBounds

namespace W866.RulerEnvelope

open W866.SidonCrops

/-- Lift a consecutive cyclic segment into an integer interval whose first mark is 1. -/
def marks (base : List ℕ) (modulus dilation start count : ℕ) : List ℕ :=
  let xs := (base.map (fun a => a * dilation % modulus)).mergeSort (fun a b => decide (a ≤ b))
  let segment := ((xs ++ xs.map (· + modulus)).drop start).take count
  let first := segment.headD 0
  segment.map (fun x => (x - first) + 1)

/-- The certificate checks every unordered sum, the number of marks and their common bound. -/
def certifies (m gain : ℕ) (xs : List ℕ) : Bool :=
  let ys := crop xs 0 m 0
  W91.RowSidonCertificate.rows 0 0 xs &&
    (decide (ys.length = m) && ascending 1 ((m - gain) ^ 2) ys)

theorem order_of_certificate {m gain : ℕ} {xs : List ℕ} (h : certifies m gain xs = true) :
    m ≤ capacity ((m - gain) ^ 2) := by
  obtain ⟨hs, others⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl, hb⟩ := Bool.and_eq_true_iff.mp others
  exact size_of_crop xs m 0 0 ((m - gain) ^ 2)
    (W91.RowSidonCertificate.sidon_of_rows hs) (of_decide_eq_true hl) hb

theorem interval_of_orders {lo hi gain : ℕ} (hgain : gain ≤ lo)
    (covered : ∀ m : ℕ, lo ≤ m → m ≤ hi → m ≤ capacity ((m - gain) ^ 2))
    (N : ℕ) (lower : (lo - gain) ^ 2 ≤ N) (upper : N < (hi + 1 - gain) ^ 2) :
    N.sqrt + gain ≤ capacity N := by
  have fromLo : lo - gain ≤ N.sqrt := Nat.le_sqrt'.2 lower
  have beforeEnd : N.sqrt < hi + 1 - gain := Nat.sqrt_lt'.2 upper
  have fit := covered (N.sqrt + gain) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at fit
  exact fit.trans (capacity_mono (Nat.sqrt_le' N))

end W866.RulerEnvelope
