"""Good-fiber exclusion for full-palette observers on a moving four-color centered rim.

The carrier of a nonuniversal Cramer word is a univariate polynomial over
Q(zeta)(t). Saturation strips every factor at which a marked color vanishes
or collides. A good projected fiber retains the degree of the quotient.
"""
import argparse,json,runpy
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_poly
home=Path(__file__).resolve().parent
low=runpy.run_path(str(home/'six-marked-sample.py'))
Rt=low['R'];T,V,W=Rt.gens()
K=fmpz_mpoly_ctx.get(('t','w'));t,w=K.gens();Z=K.constant(0)
class BadSample(Exception):pass

def run(index,name,S,phi,p,alpha):
    h=low['MODELS'][index]['torsion']
    red=lambda a:a%phi
    F=sum((int(c)*w**i for i,c in enumerate(fmpz_poly.cyclotomic(h))),Z)
    rf=lambda c:c%F
    root=next(y for y in (pow(g,(p-1)//h,p) for g in range(1,p)) if all(pow(y,j,p)!=1 for j in range(1,h)))
    def trimmed(a):
        a=list(a)
        while a and not a[-1]:a.pop()
        return a
    def primitive(A):
        A=trimmed(A)
        if not A:return []
        d=next(a for a in A if a)
        for a in A:
            if a and not d.is_one():d=d.gcd(a)
        if not d.is_one():A=[a//d for a in A]
        return A
    def dense(q):
        D=defaultdict(dict)
        for (i,k,j),val in q.to_dict().items():D[k][i,j]=val
        return [K.from_dict(D[i]) for i in range(1+max(D,default=-1))]
    def pp(A,B,divide=False):
        A=trimmed(A);n=len(B)-1;b=B[-1];Q=[]
        while A and len(A)>n:
            deg=len(A)-1-n;a=A[-1]
            if divide:
                Q=[rf(q*b) for q in Q]
                Q += [Z]*(deg+1-len(Q));Q[deg]=rf(Q[deg]+a)
            A=[rf(b*q-(a*B[i-deg] if i>=deg else Z)) for i,q in enumerate(A)]
            A=trimmed(A)
            if not divide:A=primitive(A)
        if divide:
            if A:raise AssertionError('inexact pseudo quotient')
            return primitive(Q)
        return A
    def gcd(A,B):
        A,B=primitive(A),primitive(B)
        while B:
            A,B=B,pp(A,B)
        return primitive(A)
    new=lambda C:nmod_poly(C,p)
    def modvec(A):return new([int(a(alpha,root))%p for a in A])
    def modpoly(a):return modvec(dense(a))
    def norm(a):return red(a[0]*a[1])
    def dist(a,b):return red((a[0]-b[0])*(a[1]-b[1]))
    hue=[]
    for i,j in combinations(range(6),2):
        a=dist(S[i],S[j])
        if a not in hue:hue.append(a)
    if len(hue)!=8:return dict(model=index,chart=name,colors=len(hue),status='outside-full')
    HG=[V]+hue+[red(a-b) for a,b in combinations(hue,2)]
    if any(not modpoly(g) for g in HG):raise BadSample('vanishing palette content')
    guards=[primitive(dense(g)) for g in HG]
    guards_mod=[modvec(g) for g in guards]
    if any(g.degree()!=len(s)-1 for s,g in zip(guards,guards_mod)):raise BadSample('guard degree')
    # Select a noncollinear triple among the original five pins. Prefer a
    # pair of rim sites with the center whenever possible.
    for i,j,k in combinations(range(5),3):
        point=S[i];A,B=red(S[j][1]-point[1]),red(S[j][0]-point[0])
        U,L=red(S[k][1]-point[1]),red(S[k][0]-point[0])
        D=red(A*L-B*U)
        if D:break
    H2=[red(D*D*u) for u in hue]
    DS=[(red(D*a),red(D*b)) for a,b in S]
    others=sorted(set(range(6))-{i,j,k})
    oldmod=[modpoly(q) for q in H2];dmod=[tuple(map(modpoly,P)) for P in DS]
    if not modpoly(D):raise BadSample('vanishing reference determinant')
    E,F0=red(norm(S[j])-norm(point)),red(norm(S[k])-norm(point))
    counts=Counter();pool=Counter();universal=0
    def saturated(q):
        a=primitive(dense(q))
        if not a:raise AssertionError('zero carrier')
        b=modvec(a)
        if b.degree()!=len(a)-1:raise BadSample('carrier degree')
        for g,v in zip(guards,guards_mod):
            while b.degree()>0 and b.gcd(v).degree()>0:
                h=gcd(a,g)
                if len(h)<=1:raise BadSample('accidental guard intersection')
                a=pp(a,h,True);b=modvec(a)
                if b.degree()!=len(a)-1:raise BadSample('quotient degree')
                counts['removed_divisors']+=1
        return b
    for ids in product(range(8),repeat=3):
        a,b,c=ids
        u=red(hue[a]-hue[b]+E);vv=red(hue[a]-hue[c]+F0)
        P=(red(u*L-vv*B),red(A*vv-U*u))
        eq=red(dist(P,DS[i])-H2[a])
        carrier=[eq] if eq else []
        if not carrier:
            for ell in others:
                nn=dist(P,DS[ell]);group=[red(nn-r) for r in H2]
                if all(group):carrier=group;break
            if not carrier:universal+=1;continue
        x,y=map(modpoly,P)
        norms=[(x-dmod[z][0])*(y-dmod[z][1]) for z in others]
        norm0=(x-dmod[i][0])*(y-dmod[i][1])-oldmod[a]
        accepted=set()
        for q in carrier:
            f=saturated(q);counts['carriers']+=1
            if f.degree()<=0:continue
            f=f.gcd(norm0)
            for n in norms:
                if f.degree()<=0:break
                prod=new([1])
                for r in oldmod:prod=(prod*((n-r)%f))%f
                f=f.gcd(prod)
            if f.degree()>0:
                for poly,e in f.factor()[1]:accepted.add(tuple(map(int,poly)))
        for f in accepted:pool[f]+=1
    maxwords=max(pool.values(),default=0)
    return dict(model=index,chart=name,colors=8,p=p,w=root,t=alpha,reference=[i,j,k],universal=universal,
        carrier_checks=counts['carriers'],saturation_divisions=counts['removed_divisors'],
        fibers=len(pool),max_additional=maxwords,order_bound=6+maxwords+universal,
        field_degree_histogram=dict(Counter(len(f)-1 for f in pool)))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('model',type=int);ap.add_argument('out');ap.add_argument('--chart');args=ap.parse_args()
    target=Path(args.out)
    data=json.loads(target.read_text()) if target.is_file() else []
    done={r['chart'] for r in data}
    for name,S,phi in low['charts'](low['MODELS'][args.model]):
        if name in done:continue
        if args.chart and args.chart!=name:continue
        for alpha in (432464,163342,35193,425101,27913):
            try:r=run(args.model,name,S,phi,1000081,alpha);break
            except BadSample:continue
        else:raise BadSample((args.model,name))
        data.append(r);print(name,r.get('order_bound','outside'),flush=True)
        tmp=target.with_suffix('.tmp')
        tmp.write_text(json.dumps(data,separators=(',',':'))+'\n')
        tmp.replace(target)
