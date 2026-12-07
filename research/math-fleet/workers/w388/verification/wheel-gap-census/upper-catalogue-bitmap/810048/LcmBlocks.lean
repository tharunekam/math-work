prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas

namespace W388Extension

def allDivide (m start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (m%(start+n)=0) && allDivide m start n

theorem allDivide_sound (m start n : Nat) (ok : allDivide m start n = true)
    {d : Nat} (lo : start≤d) (hi : d<start+n) : d ∣ m := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allDivide, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases Nat.lt_or_ge d (start+n) with
    | inl h => exact ih ok.2 h
    | inr h =>
      have hd : d=start+n := by omega
      exact hd ▸ Nat.dvd_of_mod_eq_zero ok.1

inductive Block where
  | leaf (count target : Nat)
  | pair (left right : Block)

def Block.size : Block → Nat
  | .leaf count _ => count
  | .pair l r => l.size+r.size

def Block.valid (big start : Nat) : Block → Bool
  | .leaf count target => decide (big%target=0) && allDivide target start count
  | .pair l r => l.valid big start && r.valid big (start+l.size)

theorem Block.sound (b : Block) {big start d : Nat} (good : b.valid big start=true)
    (lo : start≤d) (hi : d<start+b.size) : d ∣ big := by
  induction b generalizing start with
  | leaf count target =>
    simp only [Block.valid, Bool.and_eq_true, decide_eq_true_eq] at good
    exact Nat.dvd_trans (allDivide_sound _ _ _ good.2 lo hi) (Nat.dvd_of_mod_eq_zero good.1)
  | pair l r hl hr =>
    simp only [Block.valid, Bool.and_eq_true] at good
    simp only [Block.size] at hi
    cases Nat.lt_or_ge d (start+l.size) with
    | inl h => exact hl good.1 lo h
    | inr h => exact hr good.2 h (by omega)

end W388Extension
#print axioms W388Extension.Block.sound
