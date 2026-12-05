#!/usr/bin/env python3
"""Independently test ternary heights on paired projected Hill caps."""
import argparse
import itertools
import json
from collections import Counter

def coordinates(x):
    return tuple(x // 3**j % 3 for j in range(6))
def encode(v):
    return sum(x * 3**i for i, x in enumerate(v))
def add3(a, b):
    return encode((x+y)%3 for x,y in zip(digits[a], digits[b]))
def add(a, b):
    return plus[a%27][b%27] + 27*plus[a//27][b//27]
def rep(p):
    return min(p, neg[p])
def dot(p, q):
    return sum(a*b for a,b in zip(digits[p], digits[q]))%3
def row_add(x,y):
    a,b=x
    c,d=y
    return (a&~(c|d))|(c&~(a|b))|(b&d),(b&~(c|d))|(d&~(a|b))|(a&c)
def minus(x):
    return x[1],x[0]
def canonical(x):
    a,b=x
    if a|b == 0:
        return x
    return x if (a|b)&-(a|b)&a else minus(x)
class Basis:
    def __init__(self):
        self.piv={}
    def reduce(self, row):
        a,b=row
        for p,v in sorted(self.piv.items()):
            if a&p:
                a,b=row_add((a,b),minus(v))
            elif b&p:
                a,b=row_add((a,b),v)
        return a,b
    def put(self, row):
        a,b=canonical(self.reduce(row))
        if a|b:
            self.piv[(a|b)&-(a|b)]=a,b

def immediate_contradiction(forms):
    roots=list(forms)
    consequences=set()
    for i,x in enumerate(roots):
        for y in itertools.islice(roots,i):
            p=canonical(row_add(x,y))
            m=canonical(row_add(x,minus(y)))
            if p in forms and m in forms:
                return 'all-four-inequalities'
            if p in forms:
                consequences.add(m)
            if m in forms:
                consequences.add(p)
    basis=Basis()
    for c in consequences:
        basis.put(c)
    if any(basis.reduce(x)==(0,0) for x in roots):
        return 'forced-vanishing'
    raise RuntimeError('Unresolved independent height system')
def check(parameters):
    _,ux,wx,j,_,k=parameters
    u,v,*_=lines[ux]
    f,g,*_=lines[wx]
    a,b,c,d=gl[j]
    Kprime=set()
    for x in hill:
        fx,gx=dot(f,x),dot(g,x)
        z=add(x,add((0,u,neg[u])[(a*fx+b*gx)%3],(0,v,neg[v])[(c*fx+d*gx)%3]))
        Kprime.add(rep(z))
    assert len(Kprime)==56 and len(hill & Kprime)==k
    if k==56:
        return 'exact-Hill-cone'
    occupied=sorted(hill|Kprime)
    numbered={x:1<<j for j,x in enumerate(occupied)}
    doubled=hill&Kprime
    lin=Basis()
    # A projective shear fixes any choice of heights on a vector basis.
    span={0}
    for p in reversed(occupied):
        if p in span: continue
        old=tuple(span)
        span.update(add(x,y) for x in old for y in (p,neg[p]))
        lin.put((numbered[p],0))
        if len(span)==729: break
    assert len(span)==729
    required=[]
    for L in lines:
        present=[x for x in L if x in numbered]
        assert len(present)<=3
        if len(present)<3: continue
        x,y,z=present
        i,j=next((i,j) for i in (1,2) for j in (1,2)
                 if add((x,neg[x])[i-1],(y,neg[y])[j-1])==z)
        row=(numbered[x]*(i==1) | numbered[y]*(j==1),
             numbered[z] | numbered[x]*(i==2) | numbered[y]*(j==2))
        if any(q in doubled for q in present): lin.put(row)
        else: required.append(row)
    forms={canonical(lin.reduce(q)) for q in required}
    if (0,0) in forms: return 'linear-zero'
    return immediate_contradiction(forms)

digits=[coordinates(x) for x in range(729)]
plus=[[add3(a,b) for b in range(27)] for a in range(27)]
neg=[add(x,x) for x in range(729)]
pg=[x for x in range(1,729) if x==rep(x)]
patterns={'134','136','145','235','246','125','126','234','356','456'}
hill=set()
for p in pg:
    v=digits[p][::-1]
    active=''.join(str(i+1) for i,x in enumerate(v) if x)
    if active in patterns or (len(active)==6 and v.count(2)%2==0): hill.add(p)
lines=[]
seen=set()
for j,y in enumerate(pg):
    for x in pg[:j]:
        if (x,y) in seen: continue
        ln=tuple(sorted((x,y,rep(add(x,y)),rep(add(x,neg[y])))))
        seen.update(itertools.combinations(ln,2))
        lines.append(ln)
gl=[q for q in itertools.product(range(3),repeat=4) if (q[0]*q[3]-q[1]*q[2])%3]
assert len(lines)==11011 and len(gl)==48 and len(hill)==56
ap=argparse.ArgumentParser()
ap.add_argument('screen')
ap.add_argument('expected')
ap.add_argument('--start',type=int,default=0)
ap.add_argument('--end',type=int,default=507)
args=ap.parse_args()
source=json.load(open(args.screen))['parameters']
expected=json.load(open(args.expected))['rows']
counts=Counter()
for i in range(args.start,args.end):
    result=check(source[i])
    assert result==expected[i]['reason'],(i,result,expected[i]['reason'])
    counts[result]+=1
print(json.dumps({'start':args.start,'end': args.end,'total':sum(counts.values()),'counts':counts},sort_keys=True))
