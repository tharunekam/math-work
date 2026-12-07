prelude
import Init.Data.Nat.Dvd
import Init.Data.Bool
import Init.NotationExtra

namespace PrimeWidth.SevenOmissions97

private theorem fin_ext {a b : Fin 7} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

def rows : Nat → Nat
  | 0 => 67 | 1 => 71 | 2 => 73 | 3 => 79 | 4 => 83 | 5 => 89 | _ => 97

private def table : Nat → Nat
  | 0 => 0
  | 1 => 60
  | 2 => 133
  | 3 => 131
  | 4 => 66
  | 5 => 149
  | 6 => 52
  | 7 => 66
  | 8 => 0
  | 9 => 133
  | 10 => 131
  | 11 => 149
  | 12 => 60
  | 13 => 52
  | 14 => 133
  | 15 => 60
  | 16 => 0
  | 17 => 131
  | 18 => 66
  | 19 => 149
  | 20 => 52
  | 21 => 66
  | 22 => 131
  | 23 => 133
  | 24 => 0
  | 25 => 149
  | 26 => 60
  | 27 => 52
  | 28 => 66
  | 29 => 60
  | 30 => 133
  | 31 => 131
  | 32 => 0
  | 33 => 149
  | 34 => 52
  | 35 => 66
  | 36 => 60
  | 37 => 133
  | 38 => 131
  | 39 => 149
  | 40 => 0
  | 41 => 52
  | 42 => 66
  | 43 => 131
  | 44 => 133
  | 45 => 52
  | 46 => 149
  | 47 => 60
  | 48 => 0
  | _ => 0

private def pick (drop i : Nat) := table (7*drop+i)

private def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow p n && p n

private theorem allBelow_sound (p : Nat → Bool) (n : Nat) :
    allBelow p n = true → ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ i hi; exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro h i hi
    have both := Bool.and_eq_true_iff.mp h
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (fun lt => ih both.1 i lt) (fun eq => (congrArg p eq).trans both.2)

private def good (drop : Nat) : Bool :=
  allBelow (fun i => decide (i ≠ drop →
    pick drop i < 200 ∧ rows i ∣ 17273669444822 + pick drop i)) 7 &&
  allBelow (fun i => allBelow (fun j => decide
    (i ≠ drop → j ≠ drop → pick drop i = pick drop j → i=j)) 7) 7

private theorem checked : allBelow good 7 = true := by rfl

theorem after_omitting (drop : Fin 7) :
    ∃ f : Fin 7 → Nat,
      (∀ i, i≠drop → f i<200 ∧ rows i.val ∣ 17273669444822 + f i) ∧
      (∀ i j, i≠drop → j≠drop → f i=f j → i=j) := by
  have both := Bool.and_eq_true_iff.mp (allBelow_sound good 7 checked drop.val drop.isLt)
  refine ⟨fun i => pick drop.val i.val, ?_, ?_⟩
  · intro i h
    exact (of_decide_eq_true (allBelow_sound _ 7 both.1 i.val i.isLt)) (fun e => h (fin_ext e))
  · intro i j hi hj eq
    have a := allBelow_sound _ 7 both.2 i.val i.isLt
    have b := of_decide_eq_true (allBelow_sound _ 7 a j.val j.isLt)
    exact fin_ext (b (fun e => hi (fin_ext e)) (fun e => hj (fin_ext e)) eq)

#print axioms after_omitting

end PrimeWidth.SevenOmissions97
