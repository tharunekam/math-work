import Std

/-! Elementary consequences of a binary matrix intertwining two cycle adjacencies.
This module treats cyclically periodic integer coordinates. -/
namespace Ramsey552.CycleTransport

abbrev Table := Int → Int → Int

def ShiftComm (B : Table) (m : Int) : Prop :=
  ∀ x y, B (x+m) y + B (x-m) y = B x (y+m) + B x (y-m)

theorem advance (B : Table) (m : Int) (wave : ShiftComm B 1)
    (old : ShiftComm B m) (now : ShiftComm B (m+1)) : ShiftComm B (m+2) := by
  intro x y
  have xp := now (x+1) y
  have xm := now (x-1) y
  have yp := wave x (y+(m+1))
  have ym := wave x (y-(m+1))
  have previous := old x y
  grind

theorem all_shifts (B : Table) (wave : ShiftComm B 1) (n : Nat) : ShiftComm B (n:Int) := by
  have both (j : Nat) : ShiftComm B (j:Int) ∧ ShiftComm B ((j:Int)+1) := by
    induction j with
    | zero =>
      constructor
      · intro x y;simp
      · simpa using wave
    | succ j ih =>
      constructor
      · simpa only [Int.natCast_succ] using ih.2
      · have a := advance B (j:Int) wave ih.1 ih.2
        simpa only [Int.natCast_succ,Int.add_assoc,show (1:Int)+1=2 by decide] using a
  exact (both n).1

def Binary (B : Table) : Prop := ∀ x y, B x y=0 ∨ B x y=1

/-- Every row is periodic by the length of the row cycle, even when its own
column cycle has a different length. -/
theorem period_from_rows (B : Table) (binary : Binary B) (wave : ShiftComm B 1)
    (a : Nat) (row : ∀x y, B (x+a) y=B x y) : ∀x y, B x (y+a)=B x y := by
  intro x y
  have minus := row (x-a) y
  rw [show x-(a:Int)+a=x by omega] at minus
  have eq := all_shifts B wave a x y
  rw [row x y,←minus] at eq
  rcases binary x y with h|h <;> rcases binary x (y+a) with h1|h1 <;>
    rcases binary x (y-a) with h2|h2 <;> omega

theorem period_from_columns (B : Table) (binary : Binary B) (wave : ShiftComm B 1)
    (b : Nat) (col : ∀x y, B x (y+b)=B x y) : ∀x y, B (x+b) y=B x y := by
  let T := fun x y => B y x
  have bin : Binary T := fun x y=>binary y x
  have comm : ShiftComm T 1 := fun x y=>(wave y x).symm
  have pr (x y : Int) := period_from_rows T bin comm b (fun a c=>col c a) y x
  exact pr

/-- When the diagonal is zero, translation preserves every even-offset diagonal. -/
theorem even_diagonal (B : Table) (wave : ShiftComm B 1) (diag : ∀x,B x x=0)
    (m : Nat) (i : Int) : B (i+1) (i+2*(m:Int)+1) = B i (i+2*(m:Int)) := by
  induction m generalizing i with
  | zero => simp [diag]
  | succ m ih =>
    have w := wave (i+1) (i+2*(m:Int)+2)
    have old := ih (i+1)
    simp only [Int.natCast_succ]
    grind

/-- At odd period, each integral offset is congruent to an even one. -/
theorem positive_diagonal (B : Table) (wave : ShiftComm B 1) (diag : ∀x,B x x=0)
    {n : Nat} (odd : n%2=1) (period : ∀x y,B x (y+n)=B x y)
    (i j : Int) (le : i≤j) : B (i+1) (j+1)=B i j := by
  by_cases parity : (j-i)%2=0
  · let m : Nat := ((j-i)/2).toNat
    have eq : i+2*(m:Int)=j := by dsimp [m];omega
    simpa only [eq] using even_diagonal B wave diag m i
  · let m : Nat := ((j-i+n)/2).toNat
    have eq : i+2*(m:Int)=j+n := by dsimp [m];omega
    have e := even_diagonal B wave diag m i
    rw [eq,show j+(n:Int)+1=(j+1)+n by omega,period,period] at e
    exact e

/-- A symmetric zero-diagonal real or integer adjacency commuting with an odd
cycle is invariant under a unit translation. The proof here uses integers. -/
theorem diagonal (B : Table) (wave : ShiftComm B 1) (diag : ∀x,B x x=0)
    {n : Nat} (odd : n%2=1) (period : ∀x y,B x (y+n)=B x y)
    (sym : ∀x y,B x y=B y x) (i j : Int) : B (i+1) (j+1)=B i j := by
  by_cases h : i≤j
  · exact positive_diagonal B wave diag odd period i j h
  · calc
      _ = B (j+1) (i+1) := sym _ _
      _ = B j i := positive_diagonal B wave diag odd period j i (by omega)
      _ = _ := sym _ _

#print axioms all_shifts
#print axioms period_from_rows
#print axioms period_from_columns
#print axioms diagonal
end Ramsey552.CycleTransport

