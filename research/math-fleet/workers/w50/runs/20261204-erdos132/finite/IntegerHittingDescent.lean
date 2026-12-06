import IntegerHittingCore
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Range

namespace Erdos132.IntegerHitting.Expr

theorem integer_congr {x y : ℕ → ℤ} (f : Expr)
    (h : ∀ i, i < f.width → x i=y i) : f.integer x=f.integer y := by
  induction f with
  | lit => rfl
  | var i => exact h i (Nat.lt_succ_self i)
  | add f g hf hg =>
    exact congrArg₂ (·+·) (hf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (hg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))
  | sub f g hf hg =>
    exact congrArg₂ (·-·) (hf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (hg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))
  | mul f g hf hg =>
    exact congrArg₂ (·*·) (hf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (hg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))

theorem integer_mod (f : Expr) {q : ℤ} {x y : ℕ → ℤ} (h : ∀ i, x i ≡ y i [ZMOD q]) :
    f.integer x ≡ f.integer y [ZMOD q] := by
  induction f with
  | lit => rfl
  | var i => exact h i
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

theorem integer_bound (f : Expr) {x : ℕ → ℤ} {b : ℕ → ℕ} (h : ∀ i, (x i).natAbs ≤ b i) :
    (f.integer x).natAbs ≤ f.majorant b := by
  induction f with
  | lit => exact le_rfl
  | var i => exact h i
  | add f g hf hg =>
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hf hg)
  | sub f g hf hg =>
    change (f.integer x - g.integer x).natAbs ≤ _
    rw [Int.sub_eq_add_neg]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hf (by simpa using hg))
  | mul f g hf hg =>
    simpa only [integer,majorant,Int.natAbs_mul] using (Nat.mul_le_mul hf hg)

/-- A single certified integer zero of the circuit forces every point of its
small grid to be a zero. At each replacement, the old slot minus the new slot
divides the new value. The absolute majorant rules out every nonzero multiple. -/
theorem integer_grid (f : Expr) (s : List ℕ) (ok : f.test s=true)
    (t : ℕ → ℕ) (small : ∀ i, t i ≤ f.degree) :
    f.integer (fun i => (t i : ℤ)) = 0 := by
  obtain ⟨gap,zero⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨wide,steps⟩ := Bool.and_eq_true_iff.mp gap
  have wide' : f.width ≤ s.length := of_decide_eq_true wide
  have start : f.integer (fun i => (s.getD i 0 : ℤ)) = 0 := eq_of_beq zero
  let mix (j i : ℕ) : ℤ := if i<j then (s.getD i 0 : ℤ) else t i
  have go (j : ℕ) (hj : j ≤ s.length) (hz : f.integer (mix j)=0) :
      f.integer (fun i => (t i : ℤ))=0 := by
    induction j with
    | zero => simpa [mix] using hz
    | succ j ih =>
      have step : f.degree + f.majorant (boundsAt s j f.degree) < s.getD j 0 :=
        of_decide_eq_true <| List.all_eq_true.mp steps j (List.mem_range.mpr hj)
      apply ih (Nat.le_of_succ_le hj)
      let q : ℤ := (s.getD j 0 : ℤ)-(t j : ℤ)
      have cong : f.integer (mix j) ≡ f.integer (mix (j+1)) [ZMOD q] := by
        apply integer_mod
        intro i
        rcases lt_trichotomy i j with h|rfl|h
        · simp [mix,h,Nat.lt_succ_of_lt h]
        · simpa [mix,Int.modEq_iff_dvd,q] using (dvd_refl q)
        · simp [mix,not_lt_of_ge h.le,not_lt_of_ge h]
      have divisor : q ∣ f.integer (mix j) := by
        simpa [hz] using cong.symm.dvd
      have ub : (f.integer (mix j)).natAbs ≤ f.majorant (boundsAt s j f.degree) := by
        apply integer_bound
        intro i
        by_cases h : i<j
        · simp [mix,boundsAt,h]
        · simpa [mix,boundsAt,h] using small i
      have diff : q = ((s.getD j 0 - t j : ℕ) : ℤ) := by
        dsimp [q]
        rw [Nat.cast_sub (by have := small j; omega)]
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divisor
      rw [diff,Int.natAbs_natCast]
      have := small j
      omega
  apply go s.length le_rfl
  rw [←start]
  apply integer_congr
  exact fun i hi => if_pos (lt_of_lt_of_le hi wide')

end Erdos132.IntegerHitting.Expr
#print axioms Erdos132.IntegerHitting.Expr.integer_grid
