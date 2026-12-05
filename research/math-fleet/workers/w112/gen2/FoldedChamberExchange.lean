import Mathlib

/-! Integral exchange at the doubled endpoint of a folded four-row path. -/
namespace W112.FoldedChamberExchange

private def shear {B : Type*} (x : B × (ℤ × ℤ)) : B × (ℤ × ℤ) :=
  (x.1, x.2.1 + x.2.2, -x.2.2)

private theorem shear_shear {B : Type*} (x : B × (ℤ × ℤ)) : shear (shear x) = x := by
  obtain ⟨b, n, m⟩ := x
  simp [shear]

/-- If the old selected coordinates include one actual chamber and its
difference from a second actual chamber, exchange the difference for
the second chamber while preserving every integral representation. -/
theorem actual_chambers {B E : Type*} [AddCommGroup E] (old : B → E)
    (plus minus delta target : E) (difference : delta = plus - minus)
    (coordinates : ∃! x : B × (ℤ × ℤ),
      old x.1 + x.2.1 • plus + x.2.2 • delta = target) :
    ∃! x : B × (ℤ × ℤ), old x.1 + x.2.1 • plus + x.2.2 • minus = target := by
  let value (x : B × (ℤ × ℤ)) := old x.1 + x.2.1 • plus + x.2.2 • delta
  have exchange (x : B × (ℤ × ℤ)) :
      old x.1 + x.2.1 • plus + x.2.2 • minus = value (shear x) := by
    change _ = old x.1 + (x.2.1 + x.2.2) • plus + (-x.2.2) • delta
    rw [difference, add_zsmul, neg_zsmul, zsmul_sub]
    abel
  obtain ⟨x, hx, unique⟩ := coordinates
  refine ⟨shear x, ?_, ?_⟩
  · rw [exchange, shear_shear]
    exact hx
  · intro y hy
    have hs : shear y = x := unique (shear y) ((exchange y).symm.trans hy)
    simpa only [shear_shear] using congrArg shear hs

/-- An actual basis after deleting a physical coordinate lifts together
with a signed coordinate unit, as needed for a singleton path difference.
The target can be any vector satisfying the indicated spanning test. -/
theorem adjoin_coordinate {I B : Type*} [DecidableEq I] (j : I)
    (old : B → I → ℤ) (target : I → ℤ) (sign : ℤ)
    (unit : sign = 1 ∨ sign = -1)
    (coordinates : ∃! b, ∀ i, i ≠ j → old b i = target i) :
    ∃! bn : B × ℤ, ∀ i, old bn.1 i + (if i = j then sign * bn.2 else 0) = target i := by
  obtain ⟨b, hb, unique⟩ := coordinates
  have square : sign * sign = 1 := by rcases unit with h | h <;> rw [h] <;> norm_num
  refine ⟨(b, sign * (target j - old b j)), ?_, ?_⟩
  · intro i
    by_cases h : i = j
    · subst i
      simp only [if_pos rfl]
      rw [← mul_assoc, square, one_mul]
      omega
    · simpa [h] using hb i h
  · rintro ⟨b', n⟩ heq
    have same : b' = b := unique b' (by
      intro i hi
      simpa [hi] using heq i)
    subst b'
    have hj : old b j + sign * n = target j := by simpa using heq j
    have hmul : sign * n = target j - old b j := by omega
    apply Prod.ext rfl
    change n = sign * (target j - old b j)
    rw [← hmul, ← mul_assoc, square, one_mul]

end W112.FoldedChamberExchange
