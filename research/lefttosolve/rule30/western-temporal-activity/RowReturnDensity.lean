prelude
import SpatialShortGaps

namespace Rule30RowReturns
open Rule30SharpFlipTransfer (Orbit Law bit tick)
open Rule30WindowSum (total)

def near (x : Orbit) (t : Nat) (z : Int) : Nat := bit (x t z && x (t+1) z)
def gap (x : Orbit) (t : Nat) (z : Int) : Nat := bit (x t (z-1) && !x t z && x t (z+1))
def flux (l c : Bool) : Nat := if l then 2 else if c then 0 else 1
def face (x : Orbit) (t : Nat) (z : Int) := flux (x t (z-1)) (x t z)
def row (f : Int → Nat) (w : Int) (n : Nat) := total (fun i=>f (w+(i:Int))) n

private theorem row_succ (f : Int→Nat) (w : Int) (n : Nat) : row f w (n+1)=row f w n+f (w+(n:Int)) := rfl

private theorem single_step : ∀ l c r : Bool,
    bit (tick l c r)+2*bit (l && !c && r)+flux c r =
    3*bit (c && tick l c r)+flux l c := by decide

/-- Exact equality on every finite spatial interval of every row. The two fluxes
are equal on white-ended intervals containing the entire finite-support orbit. -/
theorem one_tick (x : Orbit) (law : Law x) (t : Nat) (w : Int) (n : Nat) :
    row (fun z=>bit (x (t+1) z)) w n + 2*row (gap x t) w n + face x t (w+n)
      = 3*row (near x t) w n + face x t w := by
  induction n with
  | zero => simp [row,total]
  | succ n ih =>
    let z:=w+(n:Int)
    have step:=single_step (x t (z-1)) (x t z) (x t (z+1))
    rw [←law t z] at step
    change bit (x (t+1) z)+2*gap x t z+flux (x t z) (x t (z+1))=
      3*near x t z+face x t z at step
    have shift : face x t (w+((n+1:Nat):Int))=flux (x t z) (x t (z+1)) := by
      unfold face
      rw [show w+((n+1:Nat):Int)=z+1 by dsimp [z]; omega,show z+1-1=z by omega]
    rw [shift]
    simp only [row_succ]
    change _ + _ + face x t z = _ at ih
    dsimp only [z] at ih step ⊢
    omega

def cone (r : Nat → Bool) : Nat → Nat → Bool
  | 0,j => r j
  | h+1,j => tick (cone r h j) (cone r h (j+1)) (cone r h (j+2))

private theorem cone_correct (x : Orbit) (law : Law x) (t : Nat) (w : Int) (h j : Nat) :
    cone (fun i=>x t (w+(i:Int))) h j = x (t+h) (w+(j:Int)+(h:Int)) := by
  induction h generalizing j with
  | zero => simp [cone]
  | succ h ih =>
    rw [cone,ih j,ih (j+1),ih (j+2),show t+(h+1)=t+h+1 by omega,law]
    congr 2 <;> omega

def rank (a b c d e f : Bool) : Nat :=
  let i:=bit a+2*(bit b+2*(bit c+2*(bit d+2*(bit e+2*bit f))))
  (0x4916601194946141991116164499599 >>> (2*i))%4

def rankAt (x : Orbit) (t : Nat) (w : Int) :=
  rank (x t w) (x t (w+1)) (x t (w+2)) (x t (w+3)) (x t (w+4)) (x t (w+5))

private def two (a b c d e : Bool) := tick (tick a b c) (tick b c d) (tick c d e)
private def three (a b c d e f g : Bool) := tick (two a b c d e) (two b c d e f) (two c d e f g)

private theorem cone_bound : ∀ a b c d e f g : Bool,
    let last:=three a b c d e f g
    bit last+rank b c d e f g≤2*bit (last && (d || tick c d e || two b c d e f))+rank a b c d e f := by
  decide +kernel

def prior3 (x : Orbit) (t : Nat) (z : Int) := bit (x (t+3) z && (x t z || x (t+1) z || x (t+2) z))

private theorem three_step (x : Orbit) (law : Law x) (t : Nat) (w : Int) :
    bit (x (t+3) (w+3))+rankAt x t (w+1) ≤ 2*prior3 x t (w+3)+rankAt x t w := by
  let a:=fun i:Nat=>x t (w+(i:Int))
  have c1:=cone_correct x law t w 1 2
  have c2:=cone_correct x law t w 2 1
  have c3:=cone_correct x law t w 3 0
  change tick (a 2) (a 3) (a 4)=x (t+1) (w+2+1) at c1
  change two (a 1) (a 2) (a 3) (a 4) (a 5)=x (t+2) (w+1+2) at c2
  change three (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)=x (t+3) (w+0+3) at c3
  rw [show w+2+1=w+3 by omega] at c1
  rw [show w+1+2=w+3 by omega] at c2
  rw [Int.add_zero] at c3
  have local_:=cone_bound (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
  dsimp only at local_
  rw [c1,c2,c3] at local_
  unfold prior3 rankAt
  simpa only [a,show w+((1:Nat):Int)=w+1 by omega,show w+((2:Nat):Int)=w+2 by omega,show w+((3:Nat):Int)=w+3 by omega,show w+((4:Nat):Int)=w+4 by omega,show w+((5:Nat):Int)=w+5 by omega,show w+((6:Nat):Int)=w+6 by omega,show w+((0:Nat):Int)=w by omega,Int.add_zero,
    show w+1+1=w+2 by omega,show w+1+2=w+3 by omega,show w+1+3=w+4 by omega,
    show w+1+4=w+5 by omega,show w+1+5=w+6 by omega] using local_

/-- On each individual row, for every interval with the same six boundary
bits on both sides, at least half its black observations have a same-column
black predecessor one, two, or three ticks earlier. -/
theorem three_ticks (x : Orbit) (law : Law x) (t : Nat) (w : Int) (n : Nat) :
    row (fun z=>bit (x (t+3) z)) (w+3) n + rankAt x t (w+n)
      ≤ 2*row (prior3 x t) (w+3) n+rankAt x t w := by
  induction n with
  | zero => simp [row,total]
  | succ n ih =>
    have step:=three_step x law t (w+(n:Int))
    rw [show w+(n:Int)+3=w+3+(n:Int) by omega,
      show w+(n:Int)+1=w+((n+1:Nat):Int) by omega] at step
    simp only [row_succ]
    omega

end Rule30RowReturns
#print axioms Rule30RowReturns.one_tick
#print axioms Rule30RowReturns.three_ticks
