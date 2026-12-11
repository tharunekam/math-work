"""Independent Cartesian replay of exact all-transversal and coupled masks.
Usage: python replay.py compact-inputs.json > independent-replay.json
Input is a projection of the two committed result files, not their coordinate outputs.
"""
import json, sys, hashlib
from math import isqrt, gcd, prod, comb
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction

def norm(v): return sum(x*x for x in v)
def factor(p):
    for x in range(1, isqrt(p)+1, 2):
        y=isqrt(p-x*x)
        if y%2==0 and x*x+y*y==p: return (x,y)
    raise ValueError(p)
def mul(z,w):
    a,b=z;c,d=w
    return (a*c-b*d,(a+b)*(c+d)-a*c-b*d)
def isprime(p): return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def digest(vals): return hashlib.sha256(('\n'.join(map(str,sorted(vals)))+'\n').encode()).hexdigest()

def replay(case, coupled):
    if coupled:
        name,g,L,control,pairs,n,K,edges,selected,coh_edges,coh_palette,coh_max=case
        groups=[pairs[:L]]+([pairs[L:]] if g==2 else [])
        groups=[[tuple(map(tuple,r)) for r in gp] for gp in groups]
    else:
        name,raw,n,K,edges,selected,sel_max,injective,capacity=case
        groups=[[tuple(factor(p) for p in row) for row in gp] for gp in raw]
    used={norm(z) for gp in groups for row in gp for z in row}
    def new_factor():
        p=1009
        while p in used or not isprime(p): p+=4
        used.add(p)
        return factor(p)
    rows=[]; indices=[]
    for h,gp in enumerate(groups):
        inds=[];u,v=(1,2) if coupled else [(1,2),(1,3),(2,3)][h%3]
        for pair in gp:
            inds.append(len(rows));rows.append((pair+(new_factor(),),(u,v,6-u-v)))
        indices.append(inds)
    tail=tuple(new_factor() for _ in range(3))
    Q=prod(norm(z) for factors,_ in rows for z in factors)*prod(map(norm,tail))
    def words(parity):
        return [sum(parts,()) for parts in product(*[
            [w for w in product((0,1),repeat=len(I)) if sum(w)%2==parity]
            for I in indices])]
    def coord(w,a,sign):
        z=(1,0)
        for i,(factors,cols) in enumerate(rows):
            for j,(x,y) in enumerate(factors):
                if j==w[i]: f=(x*x+y*y,0)
                else: f=(x,-y if (a&cols[j]).bit_count()%2 else y)
                z=mul(z,f)
        for col,(x,y) in enumerate(tail,1):
            z=mul(z,(x,-y if (a&col).bit_count()%2 else y))
        assert z[0]%2==1 and z[1]%2==0
        return ((sign*z[0]-1)//2,sign*z[1]//2)
    wa,wb=words(0),words(1)
    A=[(w,a,coord(w,a,1)) for w in wa for a in range(4)]
    B=[(w,a,coord(w,a,-1)) for w in wb for a in range(4)]
    assert len(A)==len(B)==n and len({p for _,_,p in A+B})==2*n
    allvals=set();sel=Counter();coh=Counter();bytr=defaultdict(set);pinsB=[set() for _ in B]
    G=0;minA=n
    for w,a,(x,y) in A:
        pin=set()
        for j,(v,b,(u,t)) in enumerate(B):
            d=(x-u)**2+(y-t)**2
            assert d>0
            allvals.add(d);pin.add(d);pinsB[j].add(d)
            G=gcd(G,d)
            if a or b: continue
            mismatch=tuple(tuple(i for i in I if w[i]!=v[i]) for I in indices)
            if not all(len(I)==1 for I in mismatch): continue
            J=tuple(I[0] for I in mismatch);sel[d]+=1;bytr[J].add(d)
            if coupled and (len(J)==1 or (J[1]==indices[1][0] and w[J[0]]==w[J[1]])):
                coh[d]+=1
                if not control:
                    F=prod(norm(rows[i][0][w[i]]) for i in range(len(rows)) if i not in J)
                    assert d==Q*F*norm(rows[J[0]][0][0])
        minA=min(minA,len(pin))
    minB=min(map(len,pinsB))
    assert len(allvals)==K and sum(sel.values())==edges and len(sel)==selected and G==1
    output=dict(name=name,n=n,K=K,completeEdges=n*n,selectedEdges=edges,selectedPalette=selected,
                minA=minA,minB=minB,gcd=G,paletteSHA256=digest(allvals),selectedSHA256=digest(sel))
    if coupled:
        assert sum(coh.values())==coh_edges and len(coh)==coh_palette and max(coh.values())==coh_max
        if not control: assert Counter(coh.values())=={k:comb(L,k) for k in range(1,L+1)}
        output.update(coherentEdges=coh_edges,coherentPalette=coh_palette,coherentMaxFiber=coh_max,coherentSHA256=digest(coh))
    else:
        assert max(sel.values())==sel_max and sum(len(v)==len(wa) for v in bytr.values())==injective
        score=Fraction()
        for d,m in sel.items():
            assert d%Q==0
            V=d//Q;cap=1
            for I in indices:
                # Count candidate mismatch rows independently, not by the closed formula.
                choices=0
                for j in I:
                    choices+=prod(sum(V%norm(z)==0 for z in rows[i][0][:2]) for i in I if i!=j)
                cap*=choices
            assert m<=cap
            score+=Fraction(m,cap)
        assert -(-score.numerator//score.denominator)==capacity
        output.update(injectiveTransversals=injective,capacityLower=str(score),selectedMaxFiber=sel_max)
    return output

if __name__=='__main__':
    data=json.load(open(sys.argv[1]))
    print(json.dumps([replay(c,False) for c in data['all']]+[replay(c,True) for c in data['coupled']],indent=2))
