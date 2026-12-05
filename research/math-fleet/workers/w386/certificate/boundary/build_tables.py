"""Reproduce the packed Lean constants from the 48 archived vertex-deletion models."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

here = Path(__file__).resolve().parent
models_file = here.parent / 'vertex-restrictions.json'
models = json.loads(models_file.read_bytes())
assert sha256(models_file.read_bytes()).hexdigest() == '8599ba86b28b5dbe0b02c77c661e568a7d52d80b1145f1705e2cbaa42a2e8425'
models.sort(key=lambda row: (row['case'], row['omitted']))
assert [(r['case'],r['omitted']) for r in models] == [(c,d) for c in (1,2,3) for d in range(16)]
triples16 = list(combinations(range(16),3))
triples = sorted(combinations(range(15),3), key=lambda row:row[::-1])
pairs = sorted(combinations(range(15),2), key=lambda row:row[::-1])
index = {p:i for i,p in enumerate(pairs)}
tables = {name:[0]*len(pairs) for name in ['cup3','cup4','cap4','cap5']}
tables['signs'] = [0]*len(triples)
depths = {k:[0]*len(pairs) for k in (3,4,5)}
witnesses=[]
for i, row in enumerate(models):
    bits=bin(int(row['model_bits'],16))[3:]
    assert len(bits)==1040
    original=dict(zip(triples16,(bit=='1' for bit in bits[:560]),strict=True))
    vertices=[x for x in range(16) if x!=row['omitted']]
    color={triple:original[tuple(vertices[x] for x in triple)] for triple in triples}
    for j,t in enumerate(triples):
        if color[t]: tables['signs'][j] |= 1<<i
    for length in (3,4,5):
        negative_five=[]
        for points in combinations(range(15),length):
            values=[color[points[j:j+3]] for j in range(length-2)]
            ends=index[points[0],points[-1]]
            if all(values) and length<5: tables['cup'+str(length)][ends] |= 1<<i
            if not any(values):
                depths[length][index[points[-2:]]] |= 1<<i
                if length>=4: tables['cap'+str(length)][ends] |= 1<<i
                if length==5 and all(not color[t] for t in combinations(points,3)):negative_five.append(points)
        if length==5:witnesses.append(negative_five[0])

def pack(values, width):
    mask=(1<<width)-1
    word=sum(x<<(width*i) for i,x in enumerate(values))
    assert all(0<=x<=mask and ((word>>(width*i))&mask)==x for i,x in enumerate(values))
    return hex(word)

def lookup(values, index):
    chunks=[values[i:i+16] for i in range(0,len(values),16)]
    def tree(lo,hi):
        if hi-lo==1: return pack(chunks[lo],48)
        mid=(lo+hi)//2
        return f'(if q < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    return f'  let j := {index}\n  let q := j >>> 4\n  let word : Nat := {tree(0,len(chunks))}\n  (word >>> (48*(j &&& 15))) &&& 0xffffffffffff\n'

data='import Init\nnamespace W386Boundary.Data\n\n'
for name,values in tables.items():
    data+=f'def {name} (index : Nat) : Nat :=\n'+lookup(values,'index')+'\n'
for i in range(5):
    data+=f'def witness{i} (index : Nat) : Nat := ({pack([s[i] for s in witnesses],4)} >>> (4*index)) &&& 15\n'
(here/'BoundaryData.lean').write_text(data+'\nend W386Boundary.Data\n')
data='import BoundaryTypes\nnamespace W386Boundary\n'
for k,values in depths.items():
    data+=f'\ndef depth{k} (a b : Point) : Nat :=\n'+lookup(values,'pair a b')
(here/'BoundaryDepthData.lean').write_text(data+'\nend W386Boundary\n')
