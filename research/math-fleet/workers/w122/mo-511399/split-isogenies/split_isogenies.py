"""Transfer saturated rational source points across every split degree-2 and degree-3 quotient."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt,lcm,prod
from pathlib import Path
import gzip,json,sys
from sympy import Poly,Symbol,QQ,primerange
from general_inputs import emit
v=Symbol('v')

def square(q):
    if q<0:return None
    u,w=isqrt(q.numerator),isqrt(q.denominator)
    return Q(u,w) if u*u==q.numerator and w*w==q.denominator else None

def qmod(z,p):return z.numerator*pow(z.denominator,-1,p)%p

def kernels3(e):
    A=-sum(e);B=sum(r*s for r,s in combinations(e,2));C=-prod(e)
    coeff=(Q(3),4*A,6*B,12*C,4*A*C-B*B)
    for p in primerange(5,90):
        if any(r.denominator%p==0 for r in e) or len({qmod(r,p) for r in e})<3:continue
        c=[qmod(v,p) for v in coeff]
        if all(((((c[0]*x+c[1])*x+c[2])*x+c[3])*x+c[4])%p for x in range(p)):return []
    poly=Poly(sum(co*v**(4-i) for i,co in enumerate(coeff)),v,domain=QQ)
    return [Q(t) for t in poly.ground_roots()]

def images(e,ps):
    for i,r in enumerate(e):
        f,g=[s for j,s in enumerate(e) if j!=i];A=2*r-f-g;B=(r-f)*(r-g);b=square(B)
        if b is None:continue
        E=[Q(0),A-2*b,A+2*b];out=[]
        for x,y in ps:
            z=x-r
            if z!=0:out.append((z+A+B/z,y*(1-B/z**2)))
        yield 2,r,E,out
    for t in kernels3(e):
        A=-sum(e);B=sum(r*s for r,s in combinations(e,2));f0=prod(t-r for r in e);k=3*t**2+2*A*t+B
        assert f0!=0
        def z(x):return x+2*k/(x-t)+4*f0/(x-t)**2
        E=[z(r) for r in e];out=[]
        for x,y in ps:
            if x!=t:out.append((z(x),y*(1-2*k/(x-t)**2-8*f0/(x-t)**3)))
        yield 3,t,E,out

def src(label):
    external={}
    for nm in ['rank12-global2.jsonl','rank7-global2.jsonl','icarm-4307-strong.jsonl']:
        p=Path(nm)
        if p.is_file():
            for r in map(json.loads,p.open()):external[r['id']]=r
    if label=='external':
        for sid,r in external.items():yield sid,r['roots'],r['final_points']
        return
    thirds={tuple(d['abc']):d for d in json.load(open('extension-witnesses.json'))} if label=='orig' else {}
    files=[Path('two-orig-certificates.jsonl.gz')] if label=='orig' else sorted(Path('.').glob('two-ray-part-*.jsonl.gz'))
    for f in files:
        for r in map(json.loads,gzip.open(f,'rt')):
            a,b,c=r['abc'];abc=a,b,c;ps=[p for p in r['initial']]
            for s in r['steps']:ps[s['replaced_index']]=s['half']
            if abc in thirds:ps.append(thirds[abc]['third'])
            ps.extend(t for t in r['torsion'] if t)
            yield f'{label}-{a}-{b}-{c}',(-a*b,-a*c,-b*c),ps

class Curves:
    def __init__(self):self.shapes=defaultdict(list);self.rows=[]
    def identify(self,roots):
        a,b,c=sorted(roots);g=b-a;span=c-a;ratio=g/span
        for i in self.shapes[ratio]:
            row=self.rows[i];u=square(Q(row['roots'][1])/g)
            if u is not None:return row,a,u
        u=Q(lcm(g.denominator,span.denominator));E=[0,int(g*u*u),int(span*u*u)]
        row=dict(id=len(self.rows),roots=E,sources=[],images=[],points={})
        self.shapes[ratio].append(len(self.rows));self.rows.append(row);return row,a,u

def main():
    name=sys.argv[1];sources=list(src(name));models=Curves()
    for sid,rr,pp in sources:
        e=tuple(map(Q,rr));r,_,_=models.identify(e);r['sources'].append(sid)
    for sid,rr,pp in sources:
        e=tuple(map(Q,rr));ps={tuple(map(Q,q)) for q in pp}
        assert all(y*y==prod(x-r for r in e) for x,y in ps)
        for deg,t,E,qs in images(e,ps):
            assert len(set(E))==3 and all(y*y==prod(x-r for r in E) for x,y in qs)
            row,a,u=models.identify(E);out=row['points'];new=0
            for x,y in qs:
                z=u*u*(x-a);w=abs(y*u**3)
                assert w*w==prod(z-r for r in row['roots'])
                if w:
                    new+=z not in out;out[z]=w
            row['images'].append([sid,deg,str(t),len(qs),new])
    ready=[r for r in models.rows if r['images']];degree=Counter(d for r in ready for s,d,t,n,k in r['images'])
    with gzip.GzipFile('isogeny-'+name+'-models.jsonl.gz','wb',mtime=0) as f,open('isogeny-'+name+'-input.txt','w') as inp:
        for r in ready:
            r['points']=[list(map(str,p)) for p in sorted(r['points'].items())]
            f.write((json.dumps(r,separators=(',',':'))+'\n').encode());emit(r['roots'],r['points'],[],inp)
    print(name,len(sources),'targets',len(ready),'outside source',sum(not r['sources'] for r in ready),'isogenies',dict(degree),'max seeds',max((len(r['points']) for r in ready),default=0),flush=True)
if __name__=='__main__':main()
