"""Independent standard-library verifier for all extra genus-two points, signed identities and rational column roots."""
import argparse,gzip,itertools,json,math
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

def sq(x):return x>=0 and math.isqrt(x.numerator)**2==x.numerator and math.isqrt(x.denominator)**2==x.denominator
def root(x):assert sq(x);return F(math.isqrt(x.numerator),math.isqrt(x.denominator))
def product(a,b):
    z=[F(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return z
def linear(xs):
    p=[F(1)]
    for x in xs:p=product(p,[-x,F(1)])
    return p
def ev(p,x):
    out=F(0)
    for t in reversed(p):out=out*x+t
    return out

def gaussian(rows):
    m=[list(u) for u in rows]
    for k in range(3):
        j=next(j for j in range(k,3) if m[j][k]);m[k],m[j]=m[j],m[k]
        a=m[k][k];m[k]=[x/a for x in m[k]]
        for j in range(3):
            if j!=k:
                h=m[j][k];m[j]=[y-h*x for y,x in zip(m[j],m[k])]
    return [m[i][-1] for i in range(3)]

def reconstruct(f,rr,centers,sg):
    seen=Counter();matrix=[]
    for x in rr[:3]:
        k=seen[x];seen[x]+=1;y=root(ev(f,x));sign=-1 if sg>>centers.index(x)&1 else 1
        h=[sign*y]
        for n in range(1,k+1):
            fd=sum(math.comb(j,n)*c*x**(j-n) for j,c in enumerate(f) if j>=n)
            h.append((fd-sum(h[i]*h[n-i] for i in range(1,n)))/(2*h[0]))
        matrix.append([math.comb(j,k)*x**(j-k) if j>=k else F(0) for j in range(3)]+[h[-1]])
    return gaussian(matrix)

def residual_no_roots(values,roots):
    p=list(map(F,values));assert len(p)>0
    for r in roots:
        assert ev(p,r)==0
        while len(p)>1 and not ev(p,r):
            q=[F(0)]*(len(p)-1);q[-1]=p[-1]
            for i in range(len(q)-2,-1,-1):q[i]=p[i+1]+r*q[i+1]
            assert p[0]==-r*q[0];p=q
    if len(p)<=1:return 1
    if len(p)==2:raise AssertionError('a rational root remains')
    if len(p)==3:
        assert not sq(p[1]**2-4*p[0]*p[2]);return 2
    den=math.lcm(*(x.denominator for x in p));v=[int(x*den) for x in p];g=math.gcd(*v);v=[x//g for x in v]
    for prime in range(2,2000):
        if any(prime%i==0 for i in range(2,math.isqrt(prime)+1)) or not v[-1]%prime:continue
        coeff=[c%prime for c in reversed(v)]
        for x in range(prime):
            h=0
            for c in coeff:h=(h*x+c)%prime
            if not h:break
        else:return prime
    # A reducible residual can have roots modulo every prime. Factor it and
    # independently validate each integer factor and its own obstruction.
    from sympy import Poly,Symbol,ZZ
    c,fs=Poly.from_list(list(reversed(v)),gens=Symbol('x'),domain=ZZ).factor_list()
    assert len(fs)>1 or fs[0][1]>1
    clean=[F(int(c))]
    for f,m in fs:
        coeff=[int(z) for z in reversed(f.all_coeffs())];assert residual_no_roots(coeff,[])
        for _ in range(m):clean=product(clean,coeff)
    assert clean==v
    return -1

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--directory',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--quartics',nargs='*',default=[])
    o=ap.parse_args();d=o.directory
    def read(f):return json.loads((d/f).read_bytes())
    charts=[]
    for line in gzip.decompress((d/'marked-census.jsonl.gz').read_bytes()).splitlines():
        i,roots,marks,_=json.loads(line);assert len(charts)==i;charts.append(([F(x*x) for x in roots],set(map(F,marks))))
    for f in ['higher-generator-seeds.json','collective-new-shapes.json']:
        for ms,rs,_ in read(f):charts.append(([F(x*x) for x in rs],{F(t)**2-rs[0]**2 for t in ms}))
    assert len(charts)==3769
    extra={};individual=set();sc=Counter()
    for i,t,k in read('genus-two-closed.json')['extra_points']:
        t=F(t);cols,marks=charts[i];assert t not in marks and t not in {-x for x in cols} and sq(math.prod(t+x for x in cols))
        assert sum(sq(t+x) for x in cols)==k<5 and (i,t) not in individual
        individual.add((i,t));extra.setdefault(i,set()).add(t);sc[k]+=1
    branches=[]
    for i,(cols,marks) in enumerate(charts):
        for x in cols:
            t=-x
            if all(sq(t+c) for c in cols):
                assert t in marks and sq(math.prod(c-x for c in cols if c!=x));branches.append(i)
    rel=read('quotient-complete.json')['relations'];types=Counter();checks=0
    for i,rr,sg,w,repeated,old in rel:
        rows=list(map(F,rr));w=F(w);cols,marks=charts[i];f=linear([-x for x in cols]);centers=sorted(marks|{-c for c in cols}|extra.get(i,set()))
        g=reconstruct(f,rows,centers,sg);gg=product(g,g)
        assert linear([*rows,w])==[f[j]-(gg[j] if j<len(gg) else 0) for j in range(6)]
        for x in set(rows):
            y=root(ev(f,x));assert ev(g,x)==(-y if sg>>centers.index(x)&1 else y)
        assert all(sq(w+c) for c in cols) and old==(w in marks) and repeated==(w in rows)
        for c in cols:
            cl=[x+c if x!=-c else math.prod(z-c for z in cols if z!=c) for x in rows]
            assert sq(math.prod(cl));checks+=1
        types[str(repeated),str(old)]+=1
    qr=Counter();proofs=Counter()
    for name in o.quartics:
        r=read(name);z=r['rational_cases'] if 'rational_cases' in r else r['root_cases']
        for record in z:
            if len(record)==6:origin,rr,cc,pol,roots,cand=record;anchor=None
            else:
                origin,rr,cc,h,pol,roots,cand=record
                anchor=h if not name.startswith('primitive-') else None
                if name.startswith('primitive-') and h:rr,cc=cc,rr
            rr=list(map(F,rr));cc=list(map(F,cc));pol=list(map(int,pol));roots=list(map(F,roots))
            assert len(set(rr))==len(set(cc))==4 and all(sq(t+c) for t in rr for c in cc)
            pr=residual_no_roots(pol,roots);proofs[pr]+=1
            for C in roots:
                assert ev(pol,C)==0
                # Two monic quadratic equations for the common squared sum of two radicals.
                den=[math.prod(t-v for j,v in enumerate(rr) if j!=i) for i,t in enumerate(rr)]
                if anchor is None:
                    A=[(C+t)*math.prod(t+v for v in cc)/(den[i]**2) for i,t in enumerate(rr)]
                else:
                    a=rr[anchor];norm=[math.prod(t+v for v in cc) for t in rr];A=[]
                    for i,t in enumerate(rr):
                        if i==anchor:
                            L=sum(1/(a-s) for s in rr if a!=s)-sum(1/(a+s) for s in cc)/2
                            A.append(((C+a)*L-F(1,2))**2*norm[i])
                        else:
                            L=math.prod(a-v for j,v in enumerate(rr) if j not in (i,anchor))/den[i]
                            A.append((C+a)*(C+t)*norm[i]*L**2)
                p=-2*(A[0]+A[1]);q=(A[0]-A[1])**2;s=-2*(A[2]+A[3]);t=(A[2]-A[3])**2
                assert (q-t)**2-p*(q-t)*(p-s)+q*(p-s)**2==0
                qr['rational_parameter_roots']+=1
            for C,w,ok in cand:
                C,w=F(C),F(w);assert C in roots and all(sq(C+t) for t in rr)
                assert ok==all(sq(w+c) for c in [*cc,C])
                assert not (C not in cc and w not in rr and ok);qr['recorded_quadratic_or_tangent_rows']+=1
    st=dict(catalogue=len(charts),certified_extra_points=len(individual),extra_square_factor_histogram=sc,full_branch_rows=branches,exact_relations=len(rel),squareclass_products=checks,
            relation_types={str(k):v for k,v in types.items()},quartic_checks=qr,univariate_residual_certificates=proofs)
    o.out.write_text(json.dumps(st,indent=2)+'\n');print(st)
if __name__=='__main__':main()
