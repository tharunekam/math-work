import Init.Omega

namespace FirstSharedPrime

/-- A candidate label in the two-flank difference interval at integer width D. -/
def Fits (label : Nat → Prop) (x H C D m p : Nat) : Prop :=
  label p ∧ x < p ∧ p ≤ x + D ∧ H < 2 * m * p ∧ 2 * m * p ≤ H + C * D

theorem multiplier_at_least {label : Nat → Prop} {x H C D M m p : Nat}
    (cut : 2 * (M - 1) * (x + D) ≤ H) (h : Fits label x H C D m p) :
    M ≤ m := by
  obtain ⟨_, _, hp, hH, _⟩ := h
  cases Nat.lt_or_ge m M with
  | inr hle => exact hle
  | inl hlt =>
    have hm : m ≤ M - 1 := by omega
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hp
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans hprod cut)) hH)

theorem two_candidates {label : Nat → Prop} {x H C D M left right : Nat}
    (cut : 2 * (M - 1) * (x + D) ≤ H)
    (phase : H < 2 * (M + 1) * x)
    (leftLabel : label left) (leftCut : x < left) (leftGap : H < 2 * M * left)
    (leftLeast : ∀ p, label p → x < p → H < 2 * M * p → left ≤ p)
    (rightLabel : label right) (rightCut : x < right)
    (rightLeast : ∀ p, label p → x < p → right ≤ p) :
    (∃ m p, Fits label x H C D m p) ↔
    Fits label x H C D M left ∨ Fits label x H C D (M + 1) right := by
  constructor
  · rintro ⟨m, p, fits⟩
    have lower := multiplier_at_least cut fits
    obtain ⟨lab, lo, hi, gap, top⟩ := fits
    cases (inferInstance : Decidable (m = M)) with
    | isTrue eq =>
      subst m
      have h := leftLeast p lab lo gap
      exact Or.inl ⟨leftLabel, leftCut, Nat.le_trans h hi, leftGap,
        Nat.le_trans (Nat.mul_le_mul_left (2 * M) h) top⟩
    | isFalse ne =>
      have hm : M + 1 ≤ m := by omega
      have hr := rightLeast p lab lo
      have rise := Nat.mul_le_mul_left (2 * (M + 1)) (Nat.le_of_lt rightCut)
      exact Or.inr ⟨rightLabel, rightCut, Nat.le_trans hr hi, Nat.lt_of_lt_of_le phase rise,
        Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hr) top⟩
  · intro h
    cases h with
    | inl hl => exact ⟨M, left, hl⟩
    | inr hr => exact ⟨M + 1, right, hr⟩

#print axioms multiplier_at_least
#print axioms two_candidates

end FirstSharedPrime
