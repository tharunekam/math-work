import Mathlib

namespace Fleet661

-- Research-only arithmetic decoder for same-full-mask valuations.
theorem rooksFull_positive_even_iff (full agree : Bool) (v e : ℕ)
    (he : e = if full then 2 + 2*v else if agree then 1 + 2*v else 0) :
    (0 < e ∧ e % 2 = 0) ↔ full = true := by
  cases full <;> cases agree <;> simp_all <;> omega

theorem rooksFull_disjoint_of_decoder {T L : Type*} [DecidableEq L]
    (decode : L → T) (labels : T → Finset L)
    (hdecode : ∀ t l, l ∈ labels t → decode l = t)
    {a b : T} (hne : a ≠ b) :
    Disjoint (labels a) (labels b) := by
  rw [Finset.disjoint_left]
  intro l ha hb
  exact hne ((hdecode a l ha).symm.trans (hdecode b l hb))

end Fleet661
