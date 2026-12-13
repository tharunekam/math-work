import itertools as it, math, json
from fractions import Fraction as F
from functools import reduce
import sympy as S
from sympy.ntheory.modular import crt

def add(z,w):return (z[0]+w[0],z[1]+w[1])
def neg(z):return (-z[0],-z[1])
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def norm(z):return z[0]**2+z[1]**2
def physical(d,w):return (sum(z[0]*v for z,v in zip(d,w)),sum(z[1]*v for z,v in zip(d,w)))
def palette(A,B):
    assert len(A)==len(B) and len(set(A+B))==2*len(A)
    V=set(); pins=[0,0]
    for c,(X,Y) in enumerate([(A,B),(B,A)]):
        for x,y in X:
            counts={}
            for u,v in Y:
                L=(x-u)**2+(y-v)**2; counts[L]=counts.get(L,0)+1
            pins[c]=max(pins[c],max(counts.values()))
            V.update(counts)
    return len(V),math.gcd(*V),pins

def setup(r):
    b=2*r+2
    pairs=[]
    for t in range(2,b+2):
        u=F(-3*(1+t),1+t+t*t)
        pairs.append((1+u,1+t*u))
    flat=sum((list(p) for p in pairs),[])
    assert len(set(flat))==2*b
    D=math.lcm(*(x.denominator for x in flat))*math.prod(S.primerange(1,2*b+1))
    roots=[(int(D*u),int(D*v)) for u,v in pairs]
    third=[-u-v for u,v in pairs]
    values=[x**3-3*x for x in third]
    assert len(set(values))==b and all(values)
    M=S.Matrix([[S.Rational(a)**k*S.Rational(t)**l for a,t in zip(values,third)] for k in range(r) for l in (0,1)])
    ns=M.nullspace(); assert len(ns)==2
    scale=math.lcm(*(int(x.q) for v in ns for x in v))
    h=[(int(ns[0][i]*scale),int(ns[1][i]*scale)) for i in range(b)]
    assert all(z!=(0,0) for z in h)
    vals=[u**3-3*D**2*u for u,v in roots]
    assert vals==[v**3-3*D**2*v for u,v in roots]
    assert all(sum(h[j][l]*vals[j]**k for j in range(b))==0 for k in range(r) for l in (0,1))
    assert all(sum(h[j][l]*(-roots[j][0]-roots[j][1])*vals[j]**k for j in range(b))==0 for k in range(r) for l in (0,1))
    C=[D**3*3**(2**k) for k in range(r)]
    signs=list(it.product((-1,1),repeat=r))
    def G(a,s):return reduce(mul,[(a,e*c) for e,c in zip(s,C)],(1,0))
    targets=[tuple(mul(z,G(a,s)) for z,a in zip(h,vals)) for s in signs]
    for j in range(b):
        local=[d[j] for d in targets]
        assert len(set(local))==len(local) and not (set(local)&set(map(neg,local)))
        assert not (set(local)&{(0,0),(1,0),(0,1),(2,0)})
    bad=set(S.factorint(D))
    for u,v in it.combinations(flat,2):bad.update(S.factorint(abs((u-v).numerator)))
    bad=sorted(p for p in bad if p>1)
    # choose pairwise coprime linear factors and one private split prime per slot
    mods=list(bad); rem=[next(x for x in range(p) if all((x-u)%p for pair in roots for u in pair)) for p in mods]
    selected=[]; p=max(mods+[2*b])+100
    for u,v in roots:
        p=int(S.nextprime(p*2))
        while p%4!=1 or p in mods:p=int(S.nextprime(p))
        selected.append(p); mods.append(p); rem.append(u%p)
    T0,step=map(int,crt(mods,rem))
    maxd=max(abs(x)+abs(y) for d in targets for x,y in d)+3
    # force both raw subperiod and safe evaluation for the superincreasing core norms
    bound=4*b*(maxd+max(abs(x) for pair in roots for x in pair)+1)+16*math.prod(1+c for c in C)**2
    T=T0+step*(max(0,(bound-T0)//step)+1)
    Q=[(T-u)*(T-v) for u,v in roots]; P=math.prod(Q); w=[P//x for x in Q]
    assert all(math.gcd(x,y)==1 for x,y in it.combinations(Q,2))
    assert all(Q[j]%p==0 for j,p in enumerate(selected))
    assert min(Q)>2*maxd and 2*maxd*sum(w)<P
    H=physical(h,w); Y=T**3-3*D**2*T
    V=[physical(d,w) for d in targets]
    assert all(v==mul(H,G(Y,s)) for v,s in zip(V,signs))
    assert len({norm(v) for v in V})==1 and H!=(0,0)
    # Genuine Gram distinction for r=1, checked separately from evaluation.
    if r==1:
        g=lambda d:tuple(d[i][0]*d[j][0]+d[i][1]*d[j][1] for i in range(b) for j in range(i+1,b))
        assert g(targets[0])!=g(targets[1])
    t=(w[0],0)
    A=[(0,0)]+[add(t,neg(v)) for v in V]+[(0,w[j]) for j in range(1,b)]
    B=V+[(v,0) for v in w]
    k,g,pins=palette(A,B); assert g==1 and min(pins)>=2**r
    # For each p, zero-to-unit in slot j is nondivisible, in other slot divisible.
    assert all(w[j]**2%p!=0 and w[(j+1)%b]**2%p==0 for j,p in enumerate(selected))
    kc,gc,pc=palette(list(map(neg,V)),V)
    assert kc==(3**r+1)//2 and pc==[1,1]
    # All cross-pinned distances in the reflected core are distinct.
    for v in V:assert len({norm(add(v,u)) for u in V})==len(V)
    record=dict(r=r,b=b,n=len(A),palette=k,gcd=g,pins=pins,core_n=len(V),core_palette=kc,core_pins=pc,selected=selected,subperiod=True)
    # Full product (r=1 only), with all witnesses preserved; compare disjoint pole weights.
    if r==1:
        alph=[]
        for j in range(b):
            ds=[d[j] for d in targets]
            alph.append([[(0,0),*ds],[(1,0),(0,1),(2,0)]] if j==0 else [[(0,0),(0,1),(2,0)],[(1,0),*ds]])
        M0=math.lcm(*range(1,2*b+1)); T1=1+M0*(1+T//M0)
        Q1=[(T1+M0*2*j)*(T1+M0*(2*j+1)) for j in range(b)]; P1=math.prod(Q1); w1=[P1//z for z in Q1]
        assert all(math.gcd(x,y)==1 for x,y in it.combinations(Q1,2)) and min(Q1)>2*maxd
        full=[]
        for ww in (w,w1):
            AA=[];BB=[]
            for ind in it.product(range(6),repeat=b):
                point=physical([alph[j][i//3][i%3] for j,i in enumerate(ind)],ww)
                (AA if sum(i//3 for i in ind)%2==0 else BB).append(point)
            pp=palette(AA,BB); assert pp[1]==1
            full.append(dict(n=len(AA),palette=pp[0],gcd=pp[1],pins=pp[2]))
        record['full']=full
    # Serialized arithmetic inputs for separate direct replay.
    inp=dict(r=r,roots=roots,D=D,h=h,C=C,T=T,Q=Q,selected=selected,targets=targets,full_weights=[w,w1] if r==1 else [])
    return record,inp

if __name__=='__main__':
    R=[]; I=[]
    for r in range(1,6):
        a,b=setup(r); R.append(a); I.append(b)
    # Encode integers as decimal strings to preserve exact JavaScript parsing.
    def strings(x):
        if isinstance(x,int):return str(x)
        if isinstance(x,(list,tuple)):return [strings(y) for y in x]
        if isinstance(x,dict):return {k:strings(v) for k,v in x.items()}
        return x
    with open('cubic-inputs.json','w') as f:json.dump(strings(I),f,separators=(',',':'));f.write('\n')
    print(json.dumps(R,separators=(',',':')))
