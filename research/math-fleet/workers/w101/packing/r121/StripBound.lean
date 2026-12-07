import Mathlib

namespace OblongPacking

/-- Count the weights of a tile once per original row (or column) it crosses. -/
private theorem strip_sum {m h : ℕ} (span : Fin m → Finset (Fin h)) (weight : Fin m → ℤ) :
    (∑ i, ((span i).card : ℤ) * weight i) =
      ∑ j : Fin h, ∑ i, if j ∈ span i then weight i else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp

/-- Horizontal and vertical strip totals determine the weighted sum of changes
in aspect. The original square tile i crosses the same number of original rows
and columns, namely its side. -/
theorem strip_balance {m W H : ℕ}
    (rows : Fin m → Finset (Fin H)) (cols : Fin m → Finset (Fin W))
    (square : ∀ i, (rows i).card = (cols i).card)
    (width height : Fin m → ℤ) (targetWidth targetHeight : ℤ)
    (rowTotal : ∀ j : Fin H, (∑ i : Fin m, if j ∈ rows i then width i else 0) = targetWidth)
    (colTotal : ∀ j : Fin W, (∑ i : Fin m, if j ∈ cols i then height i else 0) = targetHeight) :
    (∑ i, ((rows i).card : ℤ) * (width i - height i)) =
      H * targetWidth - W * targetHeight := by
  classical
  have horizontal : (∑ i, ((rows i).card : ℤ) * width i) = H * targetWidth := by
    rw [strip_sum]
    simp_rw [rowTotal]
    simp
  have vertical : (∑ i, ((rows i).card : ℤ) * height i) = W * targetHeight := by
    simp_rw [square]
    rw [strip_sum]
    simp_rw [colTotal]
    simp
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,horizontal,vertical]

/-- For an oblong dissection of a square of side s with the same strip
incidences as a W by H squared rectangle, the total of the source tile
sides is at least |H-W|s. -/
theorem strip_side_bound {m W H : ℕ}
    (rows : Fin m → Finset (Fin H)) (cols : Fin m → Finset (Fin W))
    (square : ∀ i, (rows i).card = (cols i).card)
    (width height : Fin m → ℤ) (s : ℕ)
    (rowTotal : ∀ j : Fin H, (∑ i : Fin m, if j ∈ rows i then width i else 0) = (s : ℤ))
    (colTotal : ∀ j : Fin W, (∑ i : Fin m, if j ∈ cols i then height i else 0) = (s : ℤ))
    (oblong : ∀ i, |width i - height i| ≤ 1) :
    |(H : ℤ) - W| * (s : ℤ) ≤ ∑ i, ((rows i).card : ℤ) := by
  classical
  have h := strip_balance rows cols square width height (s : ℤ) (s : ℤ) rowTotal colTotal
  rw [← sub_mul] at h
  have upper : ∀ i, ((rows i).card : ℤ) * (width i - height i) ≤ (rows i).card := by
    intro i
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp (oblong i)).2 (Nat.cast_nonneg (rows i).card)
  have lower : ∀ i, -((rows i).card : ℤ) ≤ ((rows i).card : ℤ) * (width i - height i) := by
    intro i
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp (oblong i)).1 (Nat.cast_nonneg (rows i).card)
  have ub := Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper i)
  have lb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
  rw [Finset.sum_neg_distrib] at lb
  rw [h] at ub lb
  simpa [abs_mul] using abs_le.mpr ⟨lb,ub⟩

#print axioms OblongPacking.strip_balance
#print axioms OblongPacking.strip_side_bound

end OblongPacking
