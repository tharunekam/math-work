import Init

/-! Count ordered pairs of shift indices satisfying a sum bound. The indices start
at zero, which may be used for the zero shift. The square-band theorem applies to
any truncation large enough to contain all nonzero terms. -/
namespace Erdos66.Shifts

def row (v : Nat → Nat) (u n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => row v u n m + if u + v m ≤ n then 1 else 0

def rectangle (u v : Nat → Nat) (n width : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => rectangle u v n width h + row v (u h) n width

private theorem row_cap (v : Nat → Nat) (u n m : Nat) :
    row v u n m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih => simp only [row]; split <;> omega

private theorem row_full {v : Nat → Nat} {u n m : Nat}
    (h : ∀ j, j < m → u + v j ≤ n) : row v u n m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [row, if_pos (h m (by omega)), ih (fun j hj => h j (by omega))]

private theorem row_widen (v : Nat → Nat) (u n : Nat) {l m : Nat}
    (h : l ≤ m) : row v u n l ≤ row v u n m := by
  induction m with
  | zero =>
    have he : l = 0 := by omega
    subst l
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hl : l ≤ m
    · have := ih hl
      simp only [row]
      omega
    · have : l = m + 1 := by omega
      subst l
      exact Nat.le_refl _

private theorem row_trim {v : Nat → Nat} {u n l m : Nat} (hl : l ≤ m)
    (h : ∀ j, l ≤ j → n < v j) : row v u n m = row v u n l := by
  induction m with
  | zero =>
    have he : l = 0 := by omega
    subst l
    rfl
  | succ m ih =>
    by_cases he : l ≤ m
    · have hm := h m he
      rw [row, if_neg (by omega), Nat.add_zero, ih he]
    · have : l = m + 1 := by omega
      subst l
      rfl

private theorem row_empty {v : Nat → Nat} {u n : Nat} (h : n < u) (m : Nat) :
    row v u n m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [row, if_neg (by omega), Nat.add_zero, ih]

/-- Every pair in the lower square contributes; only pairs in the upper square
can contribute. This remains true for independently chosen row/column horizons. -/
theorem square_band {u v : Nat → Nat} {n low high width height : Nat}
    (hlh : low ≤ high) (hw : high ≤ width) (hh : high ≤ height)
    (inside : ∀ i, i < low → ∀ j, j < low → u i + v j ≤ n)
    (outU : ∀ i, high ≤ i → n < u i) (outV : ∀ j, high ≤ j → n < v j) :
    low * low ≤ rectangle u v n width height ∧
      rectangle u v n width height ≤ high * high := by
  have lower : ∀ h, h ≤ low → h * low ≤ rectangle u v n width h := by
    intro h
    induction h with
    | zero => simp [rectangle]
    | succ h ih =>
      intro hn
      have ha := ih (by omega)
      have hb := row_widen v (u h) n (show low ≤ width by omega)
      rw [row_full (inside h (by omega))] at hb
      rw [Nat.succ_mul, rectangle]
      omega
  have grow : ∀ h, low ≤ h → low * low ≤ rectangle u v n width h := by
    intro h
    induction h with
    | zero =>
      intro h0
      have : low = 0 := by omega
      subst low
      simp [rectangle]
    | succ h ih =>
      intro hn
      by_cases he : low ≤ h
      · have := ih he
        rw [rectangle]
        omega
      · have heq : h + 1 = low := by omega
        rw [heq]
        exact lower low (Nat.le_refl _)
  have upper : ∀ h, rectangle u v n width h ≤ min h high * high := by
    intro h
    induction h with
    | zero => simp [rectangle]
    | succ h ih =>
      rw [rectangle]
      by_cases he : h < high
      · rw [Nat.min_eq_left (by omega)] at ih
        rw [Nat.min_eq_left (by omega), Nat.succ_mul]
        rw [row_trim hw outV]
        exact Nat.add_le_add ih (row_cap v (u h) n high)
      · rw [Nat.min_eq_right (by omega)] at ih
        rw [Nat.min_eq_right (by omega), row_empty (outU h (by omega)), Nat.add_zero]
        exact ih
  exact ⟨grow height (by omega), by simpa [Nat.min_eq_right hh] using upper height⟩

end Erdos66.Shifts
#print axioms Erdos66.Shifts.square_band
