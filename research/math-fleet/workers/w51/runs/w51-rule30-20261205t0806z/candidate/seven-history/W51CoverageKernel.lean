import Init

/-! A bounded forward calculation records every seven-center-bit history
and the next eastern color. A state at age t has processed ages below t. -/

namespace W51.CenterCoverage

structure Sample where
  row : Nat
  history : Nat
  seen : Nat
  deriving DecidableEq

def initial : Sample := ⟨1,0,0⟩
def rowStep (x : Nat) := (x <<< 2) ^^^ ((x <<< 1) ||| x)
def appendBit (word : Nat) (b : Bool) := (word >>> 1) % 64 + 64*b.toNat
def tag (w : Nat) (z : Bool) := 2*w+z.toNat

/-- At time t the stored history consists of the preceding seven center
bits; no observation is entered before all seven are present. -/
def tick (t : Nat) (v : Sample) : Sample :=
  let y := v.row.testBit (t+1)
  let observed := if t<7 then v.seen else v.seen ||| 2^(tag v.history y)
  ⟨rowStep v.row,appendBit v.history (v.row.testBit t),observed⟩

def run : Nat → Nat → Sample → Sample
  | 0,_,v => v
  | n+1,t,v => run n (t+1) (tick t v)

theorem run_add (m n t : Nat) (v : Sample) :
    run (m+n) t v=run n (t+m) (run m t v) := by
  induction m generalizing t v with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run,ih]
    rw [show t+1+m=t+(m+1) by omega]

#print axioms initial
#print axioms rowStep
#print axioms appendBit
#print axioms tag
#print axioms tick
#print axioms run
#print axioms run_add
end W51.CenterCoverage
