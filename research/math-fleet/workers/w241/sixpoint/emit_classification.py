from itertools import combinations
from pathlib import Path
import json
p=Path(__file__).resolve().parent
ix={t:i for i,t in enumerate(combinations(range(6),3))}
def ls(vals):return "["+", ".join(vals)+"]"
def pair(x):return "("+", ".join(map(str,x))+")"
q=[[] for _ in range(20)]
for quad in combinations(range(6),4):
    ids=[ix[t] for t in combinations(quad,3)];q[max(ids)].append(pair(ids))
def masks(patterns):
    result=[]
    for true,false in patterns:
        if set(true)&set(false):continue
        m=sum(1<<v for v in set(true+false));s=sum(1<<v for v in set(true));result.append((m,s))
    return sorted(set(result))
def consecutive(sub):return [ix[sub[i:i+3]] for i in range(len(sub)-2)]
true5=masks([(consecutive(t),[]) for t in combinations(range(6),5)])
false6=masks([([],consecutive(tuple(range(6))))])
conditions=[]
for lo,hi in combinations(range(6),2):
    for n,m in [(4,4),(5,3)]:
        for f in combinations(range(lo+1,hi),n-2):
            for t in combinations(range(lo+1,hi),m-2):
                conditions.append((consecutive((lo,*t,hi)),consecutive((lo,*f,hi))))
joined=masks(conditions)
expected=json.loads((p/"counts.json").read_bytes())["banned_joined_patterns"]
text="""import Std

/-! Exhaust all increasing-triple colorings on six ordered points satisfying
the four-point packet predicate. Triple indices use lexicographic order on
the 3-subsets of 0, ..., 5. At stage i, all newly determined packet tests
have maximum triple index i. Each mask below tests consecutive triples of
an explicitly enumerated chain. -/
namespace W241SixPoints
abbrev Quad := Nat × Nat × Nat × Nat
abbrev Mask := Nat × Nat

def packet (p : Nat) (q : Quad) : Bool :=
  let (a, b, c, d) := q
  let x := p.testBit a
  let y := p.testBit b
  let z := p.testBit c
  let w := p.testBit d
  ((x == y) && (y == z)) || ((x == y) && (z == w)) || ((y == z) && (z == w))

def newlyTestable : List (List Quad) :=
  QGROUPS

def extend (states : List Nat) (i : Nat) : List Nat :=
  states.flatMap fun s =>
    [s, s + 2^i].filter fun p => (newlyTestable.getD i []).all (packet p)

def packets : List Nat := (List.range 20).foldl extend [0]

def matchesMask (n : Nat) (m : Mask) : Bool := (n &&& m.1) == m.2
def permits (conditions : List Mask) (n : Nat) : Bool := !(conditions.any (matchesMask n))

def true5 : List Mask := T5
def false6 : List Mask := F6
def joined : List Mask := JOINED

def afterTrue := packets.filter (permits true5)
def afterBoth := afterTrue.filter (permits false6)
def avoiding := afterBoth.filter (permits joined)
def containing := afterBoth.filter fun n => joined.any (matchesMask n)

def expected : List Nat := EXPECTED

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts :
    packets.length = 908 ∧ afterTrue.length = 843 ∧ afterBoth.length = 842 ∧
    avoiding.length = 832 ∧ containing.length = 10 ∧ containing.Nodup ∧
    expected.all (fun n => containing.contains n) = true := by
  decide +kernel

#print axioms counts
end W241SixPoints
"""
for a,b in [["QGROUPS",ls([ls(t) for t in q])],["T5",ls(list(map(pair,true5)))],["F6",ls(list(map(pair,false6)))],["JOINED",ls(list(map(pair,joined)))],["EXPECTED",ls(list(map(str,expected)))]]:text=text.replace(a,b)
print(text,end="")
