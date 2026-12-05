"""Generate finite check tables from the signed areas of fifteen integer points."""
from itertools import combinations
from pathlib import Path
import json

here = Path(__file__).resolve().parent
rows = json.loads((here/"points.json").read_text())
assert set(rows) == {f"{k}-{d}" for k in range(1,4) for d in range(16)}
triples = sorted(combinations(range(15),3), key=lambda row:row[::-1])
pairs = sorted(combinations(range(15),2), key=lambda row:row[::-1])
index = {p:i for i,p in enumerate(pairs)}
tables = {name:[0]*len(pairs) for name in ['cup3','cup4','cap4','cap5']}
tables['signs'] = [0]*len(triples)
depths = {k:[0]*len(pairs) for k in (3,4,5)}
witnesses=[]
for i in range(48):
    row=rows[f"{1+i//16}-{i%16}"]
    x,y=row["x"],row["y"]
    assert all(x[a]<x[a+1] for a in range(14))
    def area(a,b,c):return (x[b]-x[a])*(y[c]-y[a])-(x[c]-x[a])*(y[b]-y[a])
    areas=[area(*t) for t in triples]
    assert min(map(abs,areas))==row["min_area"]>0
    color=dict(zip(triples,(v>0 for v in areas),strict=True))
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

data='import Init\nnamespace W386Planar.Data\n\n'
for name,values in tables.items():
    data+=f'def {name} (index : Nat) : Nat :=\n'+lookup(values,'index')+'\n'
for i in range(5):
    data+=f'def witness{i} (index : Nat) : Nat := ({pack([s[i] for s in witnesses],4)} >>> (4*index)) &&& 15\n'
(here/'PlanarData.lean').write_text(data+'\nend W386Planar.Data\n')
data='import PlanarBits\nnamespace W386Planar\n'
for k,values in depths.items():
    data+=f'\ndef depth{k} (a b : Point) : Nat :=\n'+lookup(values,'pair a b')
(here/'PlanarDepthData.lean').write_text(data+'\nend W386Planar\n')
