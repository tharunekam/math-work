"""Audit the full F3 incidence relaxation and every coloop of one candidate domain.
Input is the successive 13 little-endian u16 projective indices of each host.
Outputs a separating functional (if one exists) and exact compulsory host columns.
"""
import array
import hashlib
import json
import random
import sys
from pathlib import Path

N=1093
MASK=(1<<N)-1
src=Path(sys.argv[1])
raw=src.read_bytes()
data=array.array('H');data.frombytes(raw)
if sys.byteorder!='little':data.byteswap()
assert len(data)%13==0
num=len(data)//13
domain=[tuple(data[j:j+13]) for j in range(0,len(data),13)]
assert all(len(set(row))==13 and all(x<N for x in row) for row in domain)
def add(a,b):
    x,y=a
    u,v=b
    return ((x&~(u|v))|(u&~(x|y))|(y&v),
            (y&~(u|v))|(v&~(x|y))|(x&u))
def expand(row,columns):
    p=(0,0)
    for j in row:p=add(p,columns[j])
    return p
basis={}
selected=[]
def insert(i):
    x=sum(1<<j for j in domain[i])
    y=1<<(N+len(selected))
    while (x|y)&MASK:
        f=(x|y)&-(x|y)
        b=basis.get(f)
        if b is None:
            basis[f]=(x,y) if x&f else (y,x)
            selected.append(i)
            return
        x,y=add((x,y),b[::-1] if x&f else b)
def unit_columns():
    cols=[None]*N
    for j in reversed(range(N)):
        bit=1<<j
        if bit not in basis:
            cols[j]=(bit,0)
            continue
        x,y=basis[bit]
        z=(y&~MASK,x&~MASK)
        for w,sign in [((x^bit)&MASK,-1),(y&MASK,1)]:
            while w:
                f=w&-w;u=f.bit_length()-1;w^=f
                assert u>j
                v=cols[u]
                z=add(z,v if sign==1 else v[::-1])
        cols[j]=z
    return cols
rng=random.Random(460505)
for i in rng.sample(range(num),min(2600,num)):insert(i)
sweeps=[]
while True:
    cols=unit_columns()
    selected_set=set(selected)
    outside=[]
    replaceable=0
    for i,row in enumerate(domain):
        if i in selected_set:continue
        x,y=expand(row,cols)
        if (x|y)&MASK:
            outside.append(i)
            if len(outside)==130:break
        else:replaceable|=(x|y)>>N
    sweeps.append([len(selected),len(outside)])
    if not outside:break
    for i in outside:insert(i)
    assert len(selected)>sweeps[-1][0]
target=expand(range(N),cols)
nonzero=(target[0]|target[1])&MASK
separation=None
if nonzero:
    f=nonzero&-nonzero
    w=[1 if x&f else 2 if y&f else 0 for x,y in cols]
    assert sum(w)%3 and all(sum(w[j] for j in row)%3==0 for row in domain)
    separation=dict(point_weights=w,target_pairing=sum(w)%3)
projective=[]
for i in range(1,2187):
    trit=[i//3**k%3 for k in range(7)];n=sum((-v%3)*3**k for k,v in enumerate(trit))
    if i<n:projective.append(i)
assert len(projective)==1093
coloops=[]
for k,i in enumerate(selected):
    if replaceable&(1<<k):continue
    bit=1<<(N+k)
    w=[1 if x&bit else 2 if y&bit else 0 for x,y in cols]
    assert all(sum(w[j] for j in row)%3==int(l==i) for l,row in enumerate(domain))
    coloops.append(dict(file_row=i,projective_directions=sorted(projective[j] for j in domain[i]),
                        required_coefficient=sum(w)%3,dual_weights=w))
out=dict(scope='original specimen 323 conditioned on D112=1637; unrestricted coefficients in F3',
         candidate_host_count=num,domain_u16_sha256=hashlib.sha256(raw).hexdigest(),
         ternary_rank=len(selected),incremental_rank_checks=sweeps,relaxation_consistent=not bool(nonzero),
         independent_column_indices=selected,separating_functional=separation,coloops=coloops)
print(json.dumps(out,separators=(',',':')))
