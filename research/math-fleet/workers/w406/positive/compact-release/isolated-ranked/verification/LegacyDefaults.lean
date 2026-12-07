import Init

namespace MathFleet.W406.LiftedDefaults

structure Accepted where
  state : Nat
  proof : state > 0

private def decoder (n : Nat) : Nat := n + 1

private def test (s cursor : Nat) (cuts : List Accepted) : Bool :=
  decide (s > 0 ∧ cursor = (cuts.map Accepted.state).sum)

private structure Checked (s : Nat) where
  cursor : Nat
  cuts : List Accepted
  passed : PLift (test s cursor cuts = true)

private def packetCut (s cursor : Nat) (cuts : List Accepted)
    (ok : PLift (test s cursor cuts = true) := by
      constructor
      decide +kernel) : Checked s := ⟨cursor,cuts,ok⟩

private abbrev cut (code : Nat) := @packetCut (decoder code)

private def A {s : Nat} (q : Checked s) : Accepted :=
  ⟨s, (of_decide_eq_true q.passed.down : s > 0 ∧ _).1⟩

namespace Checks
noncomputable section
def p0 := cut 3 0 []
def p1 := cut 2 4 [A p0]
def p2 := packetCut 5 7 [A p0,A p1]
end
end Checks

theorem concrete : (A Checks.p2).state > 0 := (A Checks.p2).proof
#print axioms concrete
end MathFleet.W406.LiftedDefaults

