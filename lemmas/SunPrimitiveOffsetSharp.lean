module
prelude
public import lemmas.SunPrimitiveOffsetBound
import all lemmas.SunPrimitiveOffsetBound
public import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Omega
import Init.RCases
import Init.ByCases

/-! Exact largest restricted offsets between aligned powers of 9 and 25. -/
public section

namespace SunPrimitiveOffsetSharp
open SunPrimitiveOffsetBound

def IsMaximum (n M : Nat) : Prop :=
  PrimitiveOffset M ∧ M ≤ n ∧ ∀ S, PrimitiveOffset S → S ≤ n → S ≤ M

private theorem first_square {b e i : Nat} (he : e < 4*9^b)
    (hs : e=9^i ∨ e=4*9^i) : e ≤ 9^b := by
  rcases hs with rfl|rfl
  · by_cases hi : i ≤ b
    · exact Nat.pow_le_pow_of_le (by decide) hi
    have hu := Nat.pow_le_pow_of_le (a:=9) (by decide) (show b+1≤i by omega)
    rw [Nat.pow_succ] at hu
    omega
  · by_cases hi : b ≤ i
    · have := Nat.pow_le_pow_of_le (a:=9) (by decide) hi
      omega
    have hu := Nat.pow_le_pow_of_le (a:=9) (by decide) (show i+1≤b by omega)
    rw [Nat.pow_succ] at hu
    omega

private theorem second_square {d e j : Nat} (he : e < 25^(d+1))
    (hs : e=25^j ∨ e=4*25^j) : e ≤ 4*25^d := by
  have hj : 25^j < 25^(d+1) := by rcases hs with rfl|rfl <;> omega
  have h := (Nat.pow_lt_pow_iff_right (a:=25) (by decide)).mp hj
  have hu := Nat.pow_le_pow_of_le (a:=25) (by decide) (show j ≤ d by omega)
  rcases hs with rfl|rfl <;> omega

/-- Each feasible restricted square lies below its corresponding component of
the corner 9^b + 4·25^d whenever the input is below the two stated boundaries. -/
theorem aligned_upper {n b d S : Nat} (h₉ : n < 4*9^b) (h₂₅ : n < 25^(d+1))
    (hs : PrimitiveOffset S) (hn : S ≤ n) : S ≤ 9^b+4*25^d := by
  have left_lt {X Y : Nat} (hh : X+Y ≤ n) : X < 4*9^b :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right X Y) hh) h₉
  have right_lt {X Y : Nat} (hh : X+Y ≤ n) : Y < 25^(d+1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left Y X) hh) h₂₅
  obtain ⟨i,j,h|h|h⟩ := hs
  · subst S
    exact Nat.add_le_add (first_square (b:=b) (i:=i) (left_lt hn) (Or.inl rfl))
      (second_square (d:=d) (j:=j) (right_lt hn) (Or.inl rfl))
  · subst S
    exact Nat.add_le_add (first_square (b:=b) (i:=i) (left_lt hn) (Or.inr rfl))
      (second_square (d:=d) (j:=j) (right_lt hn) (Or.inl rfl))
  · subst S
    exact Nat.add_le_add (first_square (b:=b) (i:=i) (left_lt hn) (Or.inl rfl))
      (second_square (d:=d) (j:=j) (right_lt hn) (Or.inr rfl))

theorem aligned_maximum {n b d : Nat} (h₉ : n < 4*9^b) (h₂₅ : n < 25^(d+1))
    (hfit : 9^b+4*25^d ≤ n) : IsMaximum n (9^b+4*25^d) :=
  ⟨⟨b,d,Or.inr (Or.inr rfl)⟩, hfit, fun _ hs hn => aligned_upper h₉ h₂₅ hs hn⟩

def Represented (n : Nat) : Prop :=
  ∃ a b c d x y : Nat, n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2

private theorem square_add_six (x : Nat) : Represented (x^2+6) := by
  refine ⟨0,0,0,0,x,2,?_⟩
  change x^2+6=1+1+x^2+4
  omega

/-- The construction chooses the largest odd integer strictly below the smaller
of the two square-root boundaries. -/
def witnessRoot (b d : Nat) : Nat := 2*(min (2*3^b) (5^(d+1))/2)-1

def witnessInput (b d : Nat) : Nat := (witnessRoot b d)^2+6

theorem example14 :
    IsMaximum 91507150687975 38135581517461 ∧ Represented 91507150687975 ∧
    91507150687975 % 8 = 7 ∧
    5832*91507150687975 < 10000*(91507150687975-38135581517461) ∧
    10000*(91507150687975-38135581517461) < 5833*91507150687975 :=
  ⟨aligned_maximum (b:=14) (d:=9) (by decide) (by decide) (by decide),
    square_add_six 9565937, by decide, by decide, by decide⟩

theorem example203 :
    let n := witnessInput 203 138
    let M := 9^203+4*25^138
    IsMaximum n M ∧ Represented n ∧ n%8=7 ∧
    5898*n < 10000*(n-M) ∧ 10000*(n-M)<5899*n :=
  ⟨aligned_maximum (b:=203) (d:=138) (by decide) (by decide) (by decide),
    square_add_six (witnessRoot 203 138), by decide, by decide, by decide⟩

end SunPrimitiveOffsetSharp
