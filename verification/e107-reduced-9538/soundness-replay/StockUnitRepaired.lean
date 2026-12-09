prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Array.Lemmas
namespace Fleet107

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)
end Fleet107
namespace OMA.E107TraceSolver
open Fleet107
private abbrev RawClause := Array Nat
private def varId (l : Nat) := l / 2
private def maskClause (c : RawClause) : Clause :=
  c.foldl (fun acc l =>
    let b := (1 : Nat) <<< (varId l)
    if l % 2 = 0 then ⟨acc.pos ||| b, acc.neg⟩ else ⟨acc.pos, acc.neg ||| b⟩) ⟨0,0⟩
def code (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

private theorem single_hold {v : Nat → Bool} (i : Nat) (b : Bool) (hb : v i = b) :
    (maskClause #[code i b]).Holds v := by
  cases b with
  | false =>
    refine ⟨i, Or.inr ⟨?_, hb⟩⟩
    have hdiv : (i * 2 + 1) / 2 = i := by omega
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm, hdiv]
  | true =>
    refine ⟨i, Or.inl ⟨?_, hb⟩⟩
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm]

#print axioms single_hold
end OMA.E107TraceSolver
