prelude
import Init.Core

/-! Finite arithmetic flags for the seven fixed signed patterns. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace W388CorePattern

structure Tap where
  plus : Bool
  mag : Nat

structure Band where
  lo : Nat
  hi : Nat
  cost : Nat
  top : Nat
  taps : List Tap

def table : List Band := [
  ⟨5,11,1,5,[⟨true,5⟩,⟨false,5⟩]⟩,
  ⟨15,19,2,15,[⟨true,15⟩,⟨true,5⟩,⟨false,15⟩]⟩,
  ⟨20,29,3,20,[⟨true,20⟩,⟨true,10⟩,⟨false,10⟩,⟨false,20⟩]⟩,
  ⟨35,41,5,35,[⟨true,35⟩,⟨true,25⟩,⟨true,5⟩,⟨false,5⟩,⟨false,25⟩,⟨false,35⟩]⟩,
  ⟨45,50,6,45,[⟨true,45⟩,⟨true,35⟩,⟨true,15⟩,⟨true,5⟩,⟨false,15⟩,⟨false,25⟩,⟨false,45⟩]⟩,
  ⟨50,59,6,50,[⟨true,50⟩,⟨true,40⟩,⟨true,20⟩,⟨true,10⟩,⟨false,10⟩,⟨false,20⟩,⟨false,40⟩,⟨false,50⟩]⟩,
  ⟨59,61,7,50,[⟨true,50⟩,⟨true,40⟩,⟨true,20⟩,⟨true,10⟩,⟨false,10⟩,⟨false,20⟩,⟨false,40⟩,⟨false,50⟩]⟩]

def sumBy (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + sumBy f as

def allBy (f : α → Bool) : List α → Bool
  | [] => true
  | a::as => f a && allBy f as

def countBelow (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => countBelow f n + (if f n then 1 else 0)

def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => f n || anyBelow f n

def dangerous (n : Nat) : Bool :=
  !(n%5 == 0) && allBy (fun p => !(n%p == 0)) [2,3,7,13,17,23,37,43,47,53]

def index (b : Band) (a : Tap) : Nat :=
  if a.plus then b.top-a.mag else b.top+a.mag

def local (b : Band) : Bool :=
  countBelow dangerous b.hi == b.cost &&
  allBy (fun a => (index b a)%10 == 0 && Nat.ble a.mag b.lo &&
        Nat.ble b.hi (11*a.mag) && 12600%a.mag == 0) b.taps &&
  allBy (fun p => anyBelow (fun s =>
    allBy (fun a => !((s+(index b a)/10)%p == 0)) b.taps) p) [3,7]

def load (plus : Bool) (n d : Nat) : Nat :=
  sumBy (fun b => sumBy (fun a =>
    if a.plus == plus && Nat.ble (b.lo*n) (a.mag*d) && Nat.blt (a.mag*d) (b.hi*n)
    then 25200/a.mag else 0) b.taps) table

def upper (plus : Bool) : Bool :=
  allBy (fun b => allBy (fun a =>
    Nat.ble (load plus a.mag b.lo) 9764 && Nat.ble (load plus a.mag b.hi) 9764) b.taps) table

def scale : Nat := 5634437123700

def gain : Nat := sumBy (fun b => ((scale/b.lo)-(scale/b.hi)) *
  (sumBy (fun _ => 1) b.taps-b.cost)) table

theorem local_factors : allBy local table = true := rfl
theorem loads : (upper true,upper false) = (true,true) := rfl
theorem normalization : allBy (fun b => scale%b.lo == 0 && scale%b.hi == 0) table = true := rfl
theorem gain_total : gain = 854766930659 := rfl
theorem strict_slope : Nat.blt (47*5*(scale-gain)) (100*2*scale) = true := rfl

#print axioms local_factors
#print axioms loads
#print axioms normalization
#print axioms gain_total
#print axioms strict_slope
end W388CorePattern
