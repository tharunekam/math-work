"""Verify arbitrary true half menus at the literal degree-polytope corners.
The graph, normalized capacities, and every unordered polarization are exact integers.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import reduce
import hashlib,json,lzma,base64,sys
from math import gcd,lcm
here=Path(__file__).resolve().parent
for p in (here,here.parent):
    if (p/'vega_signed_inverse.py').is_file():sys.path.insert(0,str(p));break
from vega_signed_inverse import vega_dual,boundary_rays

def original(i,a,b):
    c=3*i-1;a,b=sorted((a,b))
    if b<c:return i<=b-a<=2*i-1
    b-=c
    if a<c:return b<6 and a//i==b%3
    a-=c
    if b<6:return (b-a)%6 in (1,5)
    return (b==6+a%2) if a<6 else a!=b
def verify(case):
    i=case['index'];assert i>=4 and case['variant']==[0,1]
    live,m,D,pairs=vega_dual(i,False,True)
    expect=[tuple(sum(v*a for v,a in zip(row,b)) for row in D) for b in boundary_rays(D,pairs)]
    R=[tuple(c) for c in case['source_corners']]
    assert len(R)==len(expect)==len(set(R)) and set(R)==set(expect)
    n=len(live);m=len(R);G=[v//i if v<3*i-1 else 3+v-(3*i-1) for v in live]
    groups=sorted(set(G));local={g:[j for j in range(n) if G[j]==g] for g in groups}
    A=[[j for j in range(n) if original(i,a,live[j])] for a in live]
    Z=[sum(c) for c in R]
    assert all(min(r)>=0 and all(3*sum(r[j] for j in a)>=sum(r) for a in A) for r in R)
    bank=case['group_orders']
    assert all(sorted(o)==groups for o in bank)
    selectors=[];degs=[];scales=[]
    for r,z,opts in zip(R,Z,case['corner_options'],strict=True):
        classmass={g:2*sum(r[j] for j in local[g]) for g in groups}
        scale=lcm(*(max(1,v) for v in classmass.values()))
        ss=[];dd=[]
        for kind,spec in opts:
            v=[0]*n
            if kind=='p':
                assert len(spec)==len(set(x[0] for x in spec)) and all(type(j)==int and 0<=j<n and type(y)==int and y>0 for j,y in spec)
                for j,y in spec:v[j]=scale*y
            else:
                assert kind=='g' and type(spec)==int and 0<=spec<len(bank)
                rem=z
                for g in bank[spec]:
                    t=classmass[g];used=min(t,rem);rem-=used
                    if t:
                        for j in local[g]:v[j]=(scale//t)*2*r[j]*used
                assert rem==0
            assert sum(v)==z*scale and all(0<=k<=2*scale*a for k,a in zip(v,r))
            ss.append(tuple(v));dd.append(tuple(sum(v[j] for j in a) for a in A))
        selectors.append(ss);degs.append(dd);scales.append(z*scale)
    wt=0;M=[[0]*(k+1) for k in range(m)];terms=0
    for prob,ids in case['mixture']:
        assert type(prob)==int and prob>0 and len(ids)==m and all(type(k)==int and 0<=k<len(opts) for k,opts in zip(ids,selectors))
        wt+=prob;terms+=1
        for a in range(m):
            d=degs[a][ids[a]]
            for b in range(a+1):M[a][b]+=prob*sum(x*y for x,y in zip(d,selectors[b][ids[b]]))
    assert wt==1000000
    worst=max(F(M[a][b],8*wt*scales[a]*scales[b]) for a in range(m) for b in range(a+1))
    assert worst<F(399,20000),(i,worst)
    return dict(index=i,extreme_capacities=m,orders=terms,physical_selections=sum(map(len,selectors)),
                exact_polarizations=m*(m+1)//2,upper=str(worst),gap=str(F(1,50)-worst))
if __name__=='__main__':
    f=Path(sys.argv[1]) if len(sys.argv)>1 else here/'point-corners.json.xz.b64'
    raw=lzma.decompress(base64.b64decode(f.read_text().strip(),validate=True)) if f.name.endswith('.b64') else f.read_bytes()
    cases=json.loads(raw)['cases'];assert sorted(c['index'] for c in cases)==list(range(4,16))
    receipt=[verify(c) for c in cases];print(json.dumps(dict(sha256=hashlib.sha256(raw).hexdigest(),cases=receipt,
        maximum=str(max(F(r['upper']) for r in receipt)),checks=sum(r['exact_polarizations'] for r in receipt)),indent=2,sort_keys=True))
