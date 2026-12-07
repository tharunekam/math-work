import Mathlib.Tactic.Sat.FromLRAT

namespace Fleet107LratSmoke

def numbers (xs : List Int) : String := String.intercalate (String.singleton ' ') (xs.map toString)

def header (nv nc : Nat) := String.ofList ['p', ' ', 'c', 'n', 'f', ' '] ++
  toString nv ++ String.singleton ' ' ++ toString nc ++ String.singleton '\n'

def opposed := header 1 2 ++ numbers [1,0,-1,0]
def finish := numbers [3,0,1,2,0]

lrat_proof inconsistent opposed finish

example (v : Sat.Valuation) (h : v.satisfies_fmla inconsistent.ctx_14) : False :=
  inconsistent.proof_15 v h

#print axioms inconsistent.proof_15
end Fleet107LratSmoke
