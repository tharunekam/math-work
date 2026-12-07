prelude
import EasternGapBudget

namespace Rule30GapMeaning
open Rule30GapBudget (clock short nextAge)

/-- A clock below r means that a black observation lies in the preceding r ticks of this window. -/
theorem recent (last : Nat) (b : Nat → Bool) (i r : Nat) (hr : r ≤ last) :
    clock last b i < r ↔ ∃ t, t < i ∧ i ≤ t+r ∧ b t = true := by
  induction i generalizing r with
  | zero =>
    constructor
    · intro h
      change last < r at h
      omega
    · rintro ⟨t,ht,_,_⟩
      omega
  | succ i ih =>
    cases r with
    | zero =>
      constructor
      · intro h
        omega
      · rintro ⟨t,ht,h,_⟩
        omega
    | succ r =>
      cases hb : b i with
      | true =>
        constructor
        · intro _
          exact ⟨i,by omega,by omega,hb⟩
        · intro _
          simp [clock,nextAge,hb]
      | false =>
        have toPrev : clock last b (i+1) < r+1 ↔ clock last b i < r := by
          simp only [clock,nextAge,hb,Bool.false_eq_true,if_false]
          omega
        rw [toPrev,ih r (by omega)]
        constructor
        · rintro ⟨t,ht,hd,bt⟩
          exact ⟨t,by omega,by omega,bt⟩
        · rintro ⟨t,ht,hd,bt⟩
          have ne : t ≠ i := by
            intro h
            subst t
            simp [hb] at bt
          exact ⟨t,by omega,by omega,bt⟩

theorem charge_iff (last : Nat) (b : Nat → Bool) (i : Nat) :
    short last (clock last b i) (b i) = 1 ↔
      b i = true ∧ ∃ t, t < i ∧ i ≤ t+last ∧ b t = true := by
  cases hb : b i with
  | false => simp [short]
  | true => simp [short, recent last b i last (Nat.le_refl _)]

end Rule30GapMeaning
#print axioms Rule30GapMeaning.recent
#print axioms Rule30GapMeaning.charge_iff
