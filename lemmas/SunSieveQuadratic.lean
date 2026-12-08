prelude
import lemmas.SunSieveGlobalCount

namespace SunSieveWindows

/-- A one-parameter count. Every integer above this explicit exponential
cutoff has at least 6*t² distinct positive locally surviving residuals
from the odd-odd restricted roots. -/
theorem six_square {n t : Nat} (h : 2*9^(43*t+1)<n) :
    ∃ F : (Fin t × Fin (3*t) × Bool) → Nat,
      (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ Survives (F x) ∧
        ∃ b d : Nat, t+2≤b ∧ b≤43*t+1 ∧ d<27*t ∧ n=F x+9^b+25^d := by
  have grow : ∀ m : Nat, 3*m≤9^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      have hpos : 0<9^m := Nat.pow_pos (by decide)
      omega
  have hd : 25^(9*(3*t)-1) ≤ 9^(43*t+1) := by
    calc
      25^(9*(3*t)-1) ≤ 25^(27*t) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (25^27)^t := Nat.pow_mul ..
      _ ≤ (9^43)^t := Nat.pow_le_pow_left (by decide : 25^27≤9^43) t
      _ = 9^(43*t) := (Nat.pow_mul ..).symm
      _ ≤ 9^(43*t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have col : 9*(3*t)≤3^(2*t+2) := by
    rw [Nat.pow_add,Nat.pow_mul]
    have aux := grow t
    change 9*(3*t)≤9^t*9
    omega
  have row : 2*t+2+1≤2*(t+2) := by omega
  have base : t+42*t+1=43*t+1 := by omega
  have small : 9*(3*t)=27*t := by omega
  have ⟨F,inj,rep⟩ := two_per_cell_injective (n:=n) (A:=t) (I:=t) (J:=3*t) (k:=2*t+2)
    (by rw [base]; omega) row col
  exact ⟨F,inj,by simpa only [base,small] using rep⟩

#print axioms six_square
end SunSieveWindows
