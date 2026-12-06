import CropBounds

/-! Check integer rulers built by cutting a dilated cyclic list. Only the
resulting integer marks and the checked inequalities enter the theorem. -/

namespace W866.GainThree

open W866.SidonCrops

def marks (base : List ℕ) (modulus dilation start count : ℕ) : List ℕ :=
  let xs := (base.map (fun a => a * dilation % modulus)).mergeSort (fun a b => decide (a ≤ b))
  let segment := ((xs ++ xs.map (· + modulus)).drop start).take count
  let offset := segment.headD 1 - 1
  segment.map (· - offset)

/-- Test all unordered sums using the W91 word-parallel certificate, then
check the cardinality and interval with the independently proved crop lemma. -/
def certifies (m : ℕ) (xs : List ℕ) : Bool :=
  let ys := crop xs 0 m 0
  W91.RowSidonCertificate.rows 0 0 xs &&
    (decide (ys.length = m) && ascending 1 ((m-3)^2) ys)

theorem capacity_of_certificate (m : ℕ) (xs : List ℕ) (hc : certifies m xs = true) :
    m ≤ capacity ((m-3)^2) := by
  obtain ⟨hs, h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
  exact size_of_crop xs m 0 0 ((m-3)^2)
    (W91.RowSidonCertificate.sidon_of_rows hs) (of_decide_eq_true hl) hr

theorem interval_of_orders
    (covered : ∀ m : ℕ, 100 ≤ m → m ≤ 1026 → m ≤ capacity ((m-3)^2))
    (N : ℕ) (low : 9409 ≤ N) (high : N ≤ 1048575) :
    N.sqrt + 3 ≤ capacity N := by
  have hlo : 97 ≤ N.sqrt := Nat.le_sqrt'.2 (by norm_num at * <;> omega)
  have hhi : N.sqrt < 1024 := Nat.sqrt_lt'.2 (by norm_num at * <;> omega)
  have hfit := covered (N.sqrt+3) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hfit
  exact hfit.trans (capacity_mono (Nat.sqrt_le' N))

end W866.GainThree
