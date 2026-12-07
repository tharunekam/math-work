prelude
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas

namespace Rule30CyclicAnchors

/-- A complete finite right-front word. Bit zero is the rightmost spatial site. -/
def tick (width s:Nat) : Nat := (s ^^^ ((s <<< 1) ||| (s <<< 2))) % 2^width

def walk (width:Nat) : Nat → Nat → Nat
  | 0,s=>s
  | t+1,s=>walk width t (tick width s)

theorem walk_add (width a b s:Nat) :
    walk width (a+b) s=walk width b (walk width a s) := by
  induction a generalizing s with
  | zero=>simp [walk]
  | succ a ih=>rw [Nat.succ_add,walk,ih];rfl

/-- A witnessed black odd-ray sample rules out the candidate half-size. -/
def rejected (width k delay state:Nat) : Bool :=
  (List.range k).any (fun i=>(walk width (delay+i) state).testBit (2*i+1))

end Rule30CyclicAnchors
#print axioms Rule30CyclicAnchors.walk_add
