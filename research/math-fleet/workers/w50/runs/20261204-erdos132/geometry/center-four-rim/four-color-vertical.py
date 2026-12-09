"""Test the vertical components of every full-palette moving four-rim chart.

A fixed algebraic phase t and transcendental circle/line coordinate v require
word identities coefficientwise in v. All univariate divisions are exact over
Q(zeta); good reduction retains the degree and the forbidden-color saturation.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path
import argparse,json,runpy
from flint import fmpq_poly,fmpz_poly,nmod_poly,nmod_mpoly_ctx
home=Path(__file__).resolve().parent
low=runpy.run_path(str(home/'six-marked-sample.py'))
T,V,W=low['R'].gens()
class BadSample(Exception):pass
def run(index,name,S,phi,p):
    h=low['MODELS'][index]['torsion'];F=fmpq_poly(fmpz_poly.cyclotomic(h))
    z=fmpq_poly([]);one=fmpq_poly([1])
    root=next(y for y in (pow(g,(p-1)//h,p) for g in range(1,p)) if all(pow(y,j,p)!=1 for j in range(1,h)))
    N=nmod_mpoly_ctx.get(('t','v'),p)
    mod=lambda a:nmod_poly(a,p)
    red=lambda a:a%phi
    def trim(A):
        while A and not A[-1]:A.pop()
        return A
    def inv(c):return c.xgcd(F)[1]%F
    def monic(A):
        A=trim(list(A))
        if not A:return A
        g=inv(A[-1]);return [(q*g)%F for q in A]
    def divrem(A,B):
        A=list(A);n=len(B)-1;Q=[z]*max(0,len(A)-n)
        while len(A)>n:
            d=len(A)-1-n;a=A[-1];Q[d]=a
            for i,b in enumerate(B):A[d+i]=(A[d+i]-a*b)%F
            trim(A)
        return trim(Q),A
    def gcd(A,B):
        A,B=monic(A),monic(B)
        while B:A,B=B,monic(divrem(A,B)[1])
        return A
    def groups(f):
        rows=defaultdict(lambda:defaultdict(dict))
        for (i,j,k),a in f.to_dict().items():rows[j][i][k]=int(a)
        def row(B):
            return [fmpq_poly([B[i].get(j,0) for j in range(max(B[i],default=-1)+1)]) for i in range(max(B)+1)]
        return [row(B) for j,B in rows.items()]
    def modco(c):
        b=c(root)
        if int(b.denominator)%p==0:raise BadSample('coefficient has pole')
        return int(b.numerator)*pow(int(b.denominator),-1,p)%p
    def reduce1(A):return mod([modco(c) for c in A])
    def mod2(f):
        d=defaultdict(int)
        for (i,j,k),a in f.to_dict().items():d[i,j]=(d[i,j]+int(a)*pow(root,k,p))%p
        return N.from_dict(dict(d))
    def common(f):
        rows=defaultdict(dict)
        for (i,j),a in f.to_dict().items():rows[j][i]=int(a)
        d=mod([])
        for B in rows.values():
            u=mod([B.get(i,0) for i in range(max(B)+1)]);d=d.gcd(u)
            if d.degree()==0:break
        return d
    def dist(a,b):return red((a[0]-b[0])*(a[1]-b[1]))
    def norm(a):return red(a[0]*a[1])
    H=[]
    for i,j in combinations(range(6),2):
        u=dist(S[i],S[j])
        if u not in H:H.append(u)
    if len(H)!=8:return dict(model=index,chart=name,colors=len(H),status='outside-full')
    i,j,k=1,2,3
    A,B=red(S[j][1]-S[i][1]),red(S[j][0]-S[i][0]);C,E=red(S[k][1]-S[i][1]),red(S[k][0]-S[i][0])
    D=red(A*E-B*C);assert D
    HG=[T,D]+H+[red(a-b) for a,b in combinations(H,2)]
    bad=[];badmod=[]
    for g in HG:
        ng=common(mod2(g))
        if ng.degree()<0:raise BadSample('forbidden polynomial vanishes')
        if not ng.degree():continue
        rows=groups(g);d=monic(rows[0])
        for row in rows[1:]:d=gcd(d,row)
        if len(d)-1!=ng.degree() or reduce1(d)!=ng:raise BadSample('new forbidden constant phase')
        bad.append(d);badmod.append(ng)
    points=[(red(D*a),red(D*b)) for a,b in S];HH=[red(D*D*a) for a in H]
    Q=[tuple(map(mod2,a)) for a in points];Hh=list(map(mod2,HH))
    n1,n2=red(norm(S[j])-norm(S[i])),red(norm(S[k])-norm(S[i]))
    rest=sorted(set(range(6))-{i,j,k});count=Counter();pool=Counter();universal=0
    memo={}
    def fiber(q):
        key=str(q)
        if key in memo:return memo[key]
        rows=groups(q);f=monic(min(rows,key=len))
        fm=reduce1(f)
        if fm.degree()!=len(f)-1:raise BadSample('degree')
        for g,gg in zip(bad,badmod):
            while fm.degree()>0 and fm.gcd(gg).degree()>0:
                u=gcd(f,g)
                if len(u)<=1:raise BadSample('accidental collision')
                quo,rem=divrem(f,u);assert not rem
                f=monic(quo);fm=reduce1(f)
                if fm.degree()!=len(f)-1:raise BadSample('quotient degree')
                count['saturations']+=1
        fm=fm.gcd(common(mod2(q)));memo[key]=fm
        return fm
    for a,b,c in product(range(8),repeat=3):
        u,v=red(H[a]-H[b]+n1),red(H[a]-H[c]+n2)
        point=(red(u*E-v*B),red(A*v-C*u))
        eq=red(dist(point,points[i])-HH[a]);carrier=[eq] if eq else []
        if not carrier:
            for m in rest:
                d=dist(point,points[m]);g=[red(d-r) for r in HH]
                if all(g):carrier=g;break
            if not carrier:universal+=1;continue
        count['carriers']+=len(carrier)
        Fset={}
        for q in carrier:
            f=fiber(q)
            if f.degree()>0:
                for g,e in f.factor()[1]:Fset[tuple(map(int,g))]=g
        if not Fset:continue
        x,y=map(mod2,point)
        for m in [i]+rest:
            d=(x-Q[m][0])*(y-Q[m][1])
            checks=[common(d-r) for r in ([Hh[a]] if m==i else Hh)]
            Fset={key:g for key,g in Fset.items() if any(not(q%g) for q in checks)}
            if not Fset:break
        for f in Fset:pool[f]+=1
    largest=max(pool.values(),default=0)
    return dict(model=index,chart=name,colors=8,p=p,w=root,reference=[i,j,k],universal=universal,
        carrier_checks=count['carriers'],saturation_divisions=count['saturations'],fibers=len(pool),
        max_additional=largest,order_bound=6+universal+largest,field_degree_histogram=dict(Counter(len(f)-1 for f in pool)))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('model',type=int);ap.add_argument('out');ap.add_argument('--chart');args=ap.parse_args()
    target=Path(args.out);data=json.loads(target.read_text()) if target.is_file() else []
    done={r['chart'] for r in data}
    from flint import fmpz
    for name,S,phi in low['charts'](low['MODELS'][args.model]):
        if name in done or (args.chart and args.chart!=name):continue
        for p in (1000081,1000441,1001521,1002241,1000000009):
            if not fmpz(p).is_prime() or (p-1)%low['MODELS'][args.model]['torsion']:continue
            try:r=run(args.model,name,S,phi,p);break
            except BadSample:continue
        else:raise BadSample((args.model,name))
        data.append(r);print(name,r.get('order_bound','outside'),flush=True)
        tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':'))+'\n');tmp.replace(target)
