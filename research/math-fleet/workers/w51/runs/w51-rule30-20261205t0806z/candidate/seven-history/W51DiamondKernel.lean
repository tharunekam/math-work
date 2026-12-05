import Init

/-! Packed center/east scan in a finite causal diamond, with nine history bits. -/

namespace W51.CausalDiamond

def radius (M t : Nat) : Nat := if t≤M then t else 2*M-t

def shrink (h row : Nat) : Nat :=
  (row ^^^ ((row >>> 1) ||| (row >>> 2)))%2^(2*h+1)

def nextRow (M t row : Nat) : Nat :=
  if t<M then (row <<< 2) ^^^ ((row <<< 1) ||| row) else shrink (2*M-(t+1)) row

structure Sample where
  row : Nat
  history : Nat
  seen : Nat
  deriving DecidableEq

def initial : Sample := ⟨1,0,0⟩

def tick (M t : Nat) (s : Sample) : Sample :=
  let h := radius M t
  let output := s.row.testBit (h+1)
  let code := 2*s.history+output.toNat
  let seen := if t<9 then s.seen else s.seen ||| 2^code
  ⟨nextRow M t s.row,(s.history >>> 1)%256+256*(s.row.testBit h).toNat,seen⟩

def run (M : Nat) : Nat → Nat → Sample → Sample
  | 0,_,s => s
  | k+1,t,s => run M k (t+1) (tick M t s)

theorem run_add (M a b t : Nat) (s : Sample) :
    run M (a+b) t s=run M b (t+a) (run M a t s) := by
  induction a generalizing t s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add,run,run,ih,show t+1+a=t+(a+1) by omega]

#print axioms radius
#print axioms shrink
#print axioms nextRow
#print axioms initial
#print axioms tick
#print axioms run
#print axioms run_add
end W51.CausalDiamond
