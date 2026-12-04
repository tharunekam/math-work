"""Extend the independent simultaneous Taylor-matrix audit to every even pole order."""
from pathlib import Path
from functools import lru_cache
import gzip,hashlib,itertools,json,sys
import numpy as np
import sympy as s
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'full-conic-independent'))
import hermite as h
src=here.parent/'checkpoint-full-pell'/'elliptic-search'
z=s.symbols('z')
D=37*z*z+49*z/4+1
V=67*z*z+67*z/4+1
W=2776*z**4+6775*z**3/4+6199*z*z/16+315*z/8+s.Rational(3,2)
def image(poly,p):
    return [int(t.p)*pow(int(t.q),-1,p)%p for t in reversed(s.Poly(poly,z).all_coeffs())]
def numbers(line):return list(map(int,line.split()))
def verify(p,degree):
    n=2*max(degree);h.P=p
    conv=lambda a,b:h.conv(a,b,n)
    div=lambda a,b:h.divide(a,b,n)
    h.sqrt={h.mul(x,x):x for x in range(p*p)}
    nh=next(j for j in range(2,p) if pow(j,(p-1)//2,p)!=1)
    assert pow(33,(p-1)//2,p)==p-1
    inp=(src/'full-conic-input-43.txt').read_text().splitlines()
    places=[]; rel=[]
    for a,pair in [(1,(0,1)),(0,(0,2)),(-5,(0,2)),(4,(1,2)),(3,(1,2))]:
        for poly,e in s.Poly(V-a*D,z).factor_list()[1]:
            assert e==1;places.append(poly.monic().as_expr());rel.append(pair)
    original=[numbers(t)[1:] for t in inp[5:13]]
    perm=[original.index(image(t,43)) for t in places]
    assert sorted(perm)==list(range(8))
    ordered=sorted(places,key=lambda t:original.index(image(t,43)))
    masks=[numbers(line) for line in inp[14:]]
    if p!=53:
        local=(src/f'full-conic-input-{p}.txt').read_text().splitlines()
        assert [image(t,p) for t in [D,V,W]+ordered]==[numbers(t)[1:] for t in local[1:4]+local[5:13]]
        assert [numbers(line) for line in local[14:]]==masks
    Dp,Vp,Wp=map(lambda t:image(t,p),(D,V,W)); assert Dp[-1]
    roots=[j for j in range(p*p) if h.taylor(Dp,j)[0]==0]
    assert len(roots)==2 and all(t//p for t in roots);root=roots[0]
    dt,vs,cs=[h.taylor(t,root) for t in [Dp,Vp,Wp]]
    factors=[h.taylor(image(t,p),root) for t in ordered]
    @lru_cache(None)
    def fact(mask):
        poly=[1];d=0
        for i,F in enumerate(factors):
            if mask>>i&1:poly=conv(poly,F);d+=len(F)-1
        return poly,d
    def cols(S):
        a=S+[0]*(n-len(S));out=[]
        for _ in range(max(degree)+3):
            out.append([c for t in a for c in [t%p,t//p]])
            a=[h.add(h.mul(root,c),h.coeff(a,j-1)) for j,c in enumerate(a)]
        return np.asarray(out,dtype=np.int32).T
    known={}
    if 2 in degree:
        for i,y,w,m,r,*_ in json.loads((src/f'full-conic-2-p{p}.json').read_text()):known[(2,i,y,w)]=None if r<0 else m-r
    if len(degree)>1:
        with gzip.open(src/f'full-conic-even-p{p}.tsv.gz','rt') as fp:
            for line in fp:
                d,i,y,w,m,r,*_=numbers(line);known[(d,i,y,w)]=None if r<0 else m-r
    unit=cols([1]);zero=unit*0
    def clip(a,x,y,j):return a[2*x:2*y,:j]
    stats={d:{'not_square_at_infinity':0,'full_rank':0,'survivors':[]} for d in degree};seen=set()
    for i,(a,b,c) in enumerate(masks):
        A,da=fact(a);B,db=fact(b);C,dc=fact(c)
        vden=h.sub(vs,dt);cden=h.sub(cs,conv(dt,dt))
        e=cols(h.sub(div(conv(vs,A),vden),div(conv(cs,A),cden)))
        cache={}
        for q in [1,nh]:
            p1=h.square_root(div(conv(vs,A),h.times(B,q)),n)
            p2=h.square_root(div(conv(cs,A),h.times(C,q)),n)
            cache[(1,q)]=None if p1 is None else (cols(p1),cols(div(conv(h.times(B,q),p1),vden)))
            cache[(2,q)]=None if p2 is None else (cols(p2),cols(div(conv(h.times(C,q),p2),cden)))
        for y,w in itertools.product([1,nh],repeat=2):
            for d in degree:
                l,j,m=[d+x+1-a//2 for x,a in enumerate([da,db,dc])]
                if min(l,j,m)<=0:continue
                key=(d,i,y,w);seen.add(key);R1,R2=cache[1,y],cache[2,w]
                if R1 is None or R2 is None:
                    assert known[key] is None;stats[d]['not_square_at_infinity']+=1;continue
                A1,U=R1;A2,V2=R2
                mat=np.block([[clip(A1,0,d,l),-clip(unit,0,d,j),clip(zero,0,d,m)],
                              [clip(A2,0,d,l),clip(zero,0,d,j),-clip(unit,0,d,m)],
                              [clip(e,d,2*d,l),-clip(U,d,2*d,j),clip(V2,d,2*d,m)]])
                dim=l+j+m-h.rank(mat)
                assert dim==known[key],(key,dim,known[key])
                if dim:stats[d]['survivors'].append([i,y,w,dim])
                else:stats[d]['full_rank']+=1
    assert seen==set(known)
    return dict(prime=p,scalar_nonsquare=nh,cases=len(seen),per_degree=stats)
if __name__=='__main__':
    report=[]
    for p,deg in [(43,list(range(2,29,2))),(47,list(range(2,29,2))),(53,[2])]:
        r=verify(p,deg);report.append(r);print(p,r['cases'],sum(s['full_rank'] for s in r['per_degree'].values()),flush=True)
    (here/'even-replay.json').write_text(json.dumps(report,indent=2)+'\n')
