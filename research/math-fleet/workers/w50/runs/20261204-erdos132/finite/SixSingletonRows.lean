import Init

namespace Erdos132.SixSingletonRows

inductive Site | a | b | c | d | y | z deriving DecidableEq, Repr
open Site

def index : Site → Nat
  | a => 0 | b => 1 | c => 2 | d => 3 | y => 4 | z => 5

def sites : List Site := [a,b,c,d,y,z]

/-- Each unordered pair occurs in its increasing orientation. -/
def edges : List (Site × Site) :=
  sites.flatMap fun i => (sites.filter fun j => decide (index i < index j)).map fun j => (i,j)

def kind : Site → Site → Nat
  | a,a | b,b | c,c | d,d | y,y | z,z => 0
  | a,d | d,a | b,c | c,b => 2
  | y,c | c,y | y,d | d,y | z,b | b,z | z,d | d,z | y,z | z,y => 3
  | _,_ => 1

theorem edge_iff (i j : Site) : (i,j)∈edges ↔ index i < index j := by
  cases i <;> cases j <;> decide

theorem edge_nodup : edges.Nodup := by decide

theorem multiplicities : edges.length=15 ∧
    (edges.filter (fun e => kind e.1 e.2 == 1)).length=8 ∧
    (edges.filter (fun e => kind e.1 e.2 == 2)).length=2 ∧
    (edges.filter (fun e => kind e.1 e.2 == 3)).length=5 := by decide

theorem alphabet (i j : Site) :
    kind i j=0 ∨ kind i j=1 ∨ kind i j=2 ∨ kind i j=3 := by
  cases i <;> cases j <;> decide

theorem zero_iff (i j : Site) : kind i j=0 ↔ i=j := by
  cases i <;> cases j <;> decide

end Erdos132.SixSingletonRows
#print axioms Erdos132.SixSingletonRows.edge_iff
#print axioms Erdos132.SixSingletonRows.edge_nodup
#print axioms Erdos132.SixSingletonRows.multiplicities
#print axioms Erdos132.SixSingletonRows.alphabet
#print axioms Erdos132.SixSingletonRows.zero_iff
