import W51SponsorFiniteInterfaces

/-! The exact Rule 30 one-step count in a finite spatial interval.
Across a complete spatial period its output population is determined
by the number of initial interfaces and isolated white cells. -/
namespace W51.SponsorInterfaceBalance

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open W51.SponsorFiniteInterfaces (edge)

def rise (x : Int → Bool) (p : Int) := !(x p) && x (p+1)
def gap (x : Int → Bool) (p : Int) := x (p-1) && !(x p) && x (p+1)

def count (x : Int → Bool) (lo : Int) : Nat → Nat
  | 0 => 0
  | n+1 => count x lo n+(x (lo+n)).toNat

private theorem truth (a b c : Bool) :
    (rule a b c).toNat+2*(a && !b && c).toNat=(xor a b).toNat+(!b && c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private theorem rising_change (a b : Bool) :
    2*(!a && b).toNat+a.toNat=(xor a b).toNat+b.toNat := by
  cases a <;> cases b <;> decide

theorem interval (x : Int → Bool) (lo : Int) (n : Nat) :
    count (evol x 1) lo n+2*count (gap x) lo n=
      count (edge x) (lo-1) n+count (rise x) lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    have bit : (evol x 1 (lo+n)).toNat+2*(gap x (lo+n)).toNat=
        (edge x (lo+n-1)).toNat+(rise x (lo+n)).toNat := by
      unfold edge gap rise
      rw [show lo+(n:Int)-1+1=lo+n by omega]
      exact truth (x (lo+n-1)) (x (lo+n)) (x (lo+n+1))
    rw [show lo-1+(n:Int)=lo+n-1 by omega]
    omega

theorem rises (x : Int → Bool) (lo : Int) (n : Nat) :
    2*count (rise x) lo n+(x lo).toNat=count (edge x) lo n+(x (lo+n)).toNat := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    have bit := rising_change (x (lo+n)) (x (lo+n+1))
    change 2*(rise x (lo+n)).toNat+(x (lo+n)).toNat=
      (edge x (lo+n)).toNat+(x (lo+n+1)).toNat at bit
    rw [show lo+(↑(n+1):Int)=lo+n+1 by omega]
    omega

private theorem displacement (x : Int → Bool) (lo : Int) (n : Nat) :
    count x (lo-1) n+(x (lo+n-1)).toNat=(x (lo-1)).toNat+count x lo n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    rw [show lo+(↑(n+1):Int)-1=lo+n by omega,show lo-1+(n:Int)=lo+n-1 by omega]
    omega

/-- A period containing R rising edges has exactly 3R-2G black cells
on the next row, where G is the number of isolated whites. -/
theorem periodic_balance (x : Int → Bool) (lo : Int) (p : Nat)
    (period : ∀ j, x (j+p)=x j) :
    2*count (evol x 1) lo p+4*count (gap x) lo p=3*count (edge x) lo p := by
  have a := interval x lo p
  have b := rises x lo p
  rw [period] at b
  have c := displacement (edge x) lo p
  have ep : edge x (lo+p-1)=edge x (lo-1) := by
    unfold edge
    rw [show lo+p-1=lo-1+p by omega,period,
      show lo-1+p+1=lo+p by omega,period,show lo-1+1=lo by omega]
  rw [ep] at c
  omega

#print axioms interval
#print axioms rises
#print axioms periodic_balance
end W51.SponsorInterfaceBalance
