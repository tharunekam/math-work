"""Emit a binary search witness table; Lean rechecks the full column equality."""
from pathlib import Path
from itertools import permutations,combinations
r=Path(__file__).resolve().parent
models=[list(map(int,s.split(','))) for s in (r/'rank-seven-masks.csv').read_text().splitlines()]
def pack(xs):
    h=0
    for x in xs:h=128*h+x
    return h
db={}
for n,ms in enumerate(models):
    for order in permutations(range(7)):
        if not all(ms[i]&ms[j] for i,j in combinations(order[:6],2)):continue
        cols=sorted(sum(1<<a for a,b in enumerate(order) if ms[b]>>p&1) for p in range(13))
        key=pack(cols);w=n+16*sum(b<<(3*a) for a,b in enumerate(order))
        db.setdefault(key,w)
assert len(db)==1457
def tree(vals):
    if not vals:return '.leaf'
    i=len(vals)//2;k,v=vals[i]
    return f'(.node {k} {v} {tree(vals[:i])} {tree(vals[i+1:])})'
parts=[]
def factored(vals):
    if len(vals)<=31:
        name=f'orbitPart{len(parts)}'
        parts.append(f'private def {name} : OrbitTree := '+tree(vals))
        return name
    i=len(vals)//2;k,v=vals[i]
    return f'(.node {k} {v} {factored(vals[:i])} {factored(vals[i+1:])})'
top=factored(sorted(db.items()))
rows='[\n'+',\n'.join(' ['+','.join(map(str,ms))+']' for ms in models)+'\n]'
src="""import SevenEnumerate
namespace E19Seven
set_option maxRecDepth 100000
set_option maxHeartbeats 0
inductive OrbitTree where
  | leaf
  | node (key code : Nat) (less greater : OrbitTree)

def OrbitTree.lookup : OrbitTree → Nat → Nat
  | .leaf,_ => 15
  | .node key code l r,x => if x<key then l.lookup x else if key<x then r.lookup x else code

def sevenModels : List (List Nat) := """+rows+"""
"""+'\n'.join(parts)+"""
def orbitTable : OrbitTree := """+top+"""
def orbitKey (cols : List Nat) := cols.foldl (fun acc x => 128*acc+x) 0
def lineOrder (code : Nat) := (List.range 7).map (fun i => (code / 16 / 8^i)%8)
def columnsOf (rows : List Nat) :=
  ((List.range 13).map (fun p => ((List.range rows.length).filter
    (fun i => rows[i]!.testBit p)).foldl (fun a i => a+2^i) 0)).mergeSort (· ≤ ·)
def certifies (cols : List Nat) : Bool := Id.run do
  let c := orbitTable.lookup (orbitKey cols)
  let idx := c%16
  let order := lineOrder c
  let model := sevenModels[idx]!
  return decide (idx<sevenModels.length ∧ order.mergeSort (· ≤ ·)=List.range 7 ∧
    columnsOf (order.map (fun i => model[i]!))=cols)

def validatedCore (core : List Nat) : Bool :=
  (privateChoices ((List.range 6).map (degreeAt core))).all fun counts =>
    (classColumns core counts).all certifies
end E19Seven
"""
(r/'SevenOrbitTable.lean').write_text(src)
