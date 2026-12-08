"""Produce and recheck explicit integral row relations for all capped observer orbits."""
import argparse
import collections
import functools
import json
import math
import re
from pathlib import Path

Z = (0, 0, 0)
I = (1, 0, 0)
T = (0, 1, 0)
X = (Z, I, Z)
Y = (Z, Z, I)
ONE = (I, Z, Z)
CAP = (0, 1, 2, 1, 3, 4, 2, 4, 5)

def add(a, b):
    return tuple(x+y for x,y in zip(a,b))

def sub(a, b):
    return tuple(x-y for x,y in zip(a,b))

def scale(k, a):
    return tuple(k*v for v in a)

def mul(a, b):
    if a==Z or b==Z: return Z
    if a==I: return b
    if b==I: return a
    if a[1:]==(0,0): return scale(a[0], b)
    if b[1:]==(0,0): return scale(b[0], a)
    u,v,w=a
    x,y,z=b
    h3=v*z+w*y
    h4=w*z
    # t^3=5t^2-6t+1, t^4=19t^2-29t+5.
    return (u*x+h3+5*h4, u*y+v*x-6*h3-29*h4, u*z+v*y+w*x+5*h3+19*h4)

def vector_op(op, a, b):
    return tuple(op(x,y) for x,y in zip(a,b))

def smul(d, a):
    return tuple(mul(d,x) for x in a)

def prod(a, b):
    v=[Z]*6
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            k=CAP[3*i+j]
            v[k]=add(v[k],mul(x,y))
    return tuple(v)

def lc(a):
    return (a,Z,Z)

def equations(kind,word):
    hept=kind=='hept'
    raw=0x101021148a04a440 if hept else 0x2201490002440000
    order=(0,1,2,3,4,5,6) if hept else (0,1,3,2,4,5,6)
    old=(I,T,(1,-2,1)) if hept else (I,(4,0,0),(3,0,0))
    def edge(i,j):
        a,b=sorted((order[i],order[j]))
        if a==b: return Z
        index=a*(13-a)//2+b-a-1
        return old[(raw>>(3*index))%8]
    radix,offset=(5,0) if hept else (4,1)
    digits=[word//radix**i%radix+offset for i in range(7)]
    assert 4 in digits and (not hept or len(set(digits))>=4)
    h=[X if d==3 else Y if d==4 else lc(old[d]) for d in digits]
    A,C=edge(0,1),edge(0,2)
    t=sub(add(A,C),edge(1,2))
    g=sub(scale(4,mul(A,C)),mul(t,t))
    def lin(base,a,b):
        return vector_op(add,lc(base),vector_op(sub,a,b))
    u,v=lin(A,h[0],h[1]),lin(C,h[0],h[2])
    rows=[]
    for i in (3,4,5,6):
        d=edge(0,i)
        W,Zi=sub(add(A,d),edge(1,i)),sub(add(C,d),edge(2,i))
        cu=sub(scale(2,mul(C,W)),mul(t,Zi))
        cv=sub(scale(2,mul(A,Zi)),mul(t,W))
        r=vector_op(add,smul(g,vector_op(sub,vector_op(sub,h[i],h[0]),lc(d))),vector_op(add,smul(cu,u),smul(cv,v)))
        rows.extend(prod(r,s) for s in (ONE,X,Y))
    rows.append(vector_op(sub,vector_op(add,vector_op(sub,smul(C,prod(u,u)),smul(t,prod(u,v))),smul(A,prod(v,v))),smul(g,prod(h[0],ONE))))
    targets=[prod(ONE,ONE),prod(X,ONE),prod(Y,ONE),prod(vector_op(sub,X,ONE),vector_op(sub,Y,ONE))]
    return rows, targets

def divide_content(a):
    g=0
    for c in a:
        for v in c:
            g=math.gcd(g,v)
            if g==1:return a
    return [tuple(i//g for i in c) for c in a] if g else a

def reduce_by(a, basis):
    for k,p in basis:
        f=a[k]
        if f==Z: continue
        g=p[k]
        a=divide_content([sub(mul(g,v),mul(f,w)) for v,w in zip(a,p)])
    return a

def identity(rows,targets):
    n=len(rows)
    basis=[]
    for i,row in enumerate(rows):
        a=list(row)+[I if j==i else Z for j in range(n)]+[Z]
        r=reduce_by(a,basis)
        k=next((k for k in range(6) if r[k]!=Z),None)
        if k is not None: basis.append((k,r))
    for j,target in enumerate(targets):
        r=reduce_by(list(target)+[Z]*n+[I],basis)
        if any(c!=Z for c in r[:6]): continue
        d=r[-1]
        assert d!=Z
        weights=[(i,scale(-1,c)) for i,c in enumerate(r[6:-1]) if c!=Z]
        # Independent substitution into all six original monomial coefficients.
        for k in range(6):
            assert mul(d,target[k])==functools.reduce(add,(mul(c,rows[i][k]) for i,c in weights),Z)
        return [j,d,weights]
    raise ValueError('target not in span')

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('bank',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    arms=re.findall(r'\| \.(hex|hept)=>#\[([\d,\s]+)\]',args.bank.read_text())
    assert len(arms)==2
    counts=collections.Counter()
    max_bits=0
    all_sizes=collections.Counter()
    with args.output.open('w') as out:
        for kind,chunk in arms:
            words=[int(s) for s in chunk.split(',')]
            assert len(words)=={'hex':1444,'hept':3648}[kind]
            for w in words:
                rows,targets=equations(kind,w)
                j,d,weights=identity(rows,targets)
                bits=max(abs(v).bit_length() for c in [d,*[a for _,a in weights]] for v in c)
                max_bits=max(bits,max_bits)
                counts[kind,j]+=1
                all_sizes[len(weights)]+=1
                out.write(json.dumps([kind,w,j,d,weights],separators=(',',':'))+'\n')
    print(json.dumps({'targets':{f'{k}-{j}':n for (k,j),n in sorted(counts.items())},
                      'support_sizes':dict(sorted(all_sizes.items())), 'max_integer_bits':max_bits},sort_keys=True))
if __name__=='__main__':main()
