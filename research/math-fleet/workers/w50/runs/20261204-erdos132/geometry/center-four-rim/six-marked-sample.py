"""Exact six-site specialization on the low angular models of a centered four-rim frame."""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import argparse,json,random
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpz

MODELS=json.loads('[{"dimension":0,"palette":3,"torsion":4,"pins":[[0,0],[0,1],[0,2],[0,3]],"flats":6},{"dimension":0,"palette":3,"torsion":5,"pins":[[0,0],[0,1],[0,2],[0,3]],"flats":24},{"dimension":0,"palette":3,"torsion":6,"pins":[[0,0],[0,1],[0,2],[0,3]],"flats":24},{"dimension":0,"palette":3,"torsion":6,"pins":[[0,0],[0,1],[0,2],[0,4]],"flats":24},{"dimension":0,"palette":3,"torsion":6,"pins":[[0,0],[0,1],[0,3],[0,4]],"flats":12},{"dimension":0,"palette":3,"torsion":12,"pins":[[0,0],[0,1],[0,2],[0,3]],"flats":24},{"dimension":0,"palette":3,"torsion":12,"pins":[[0,0],[0,2],[0,5],[0,7]],"flats":24},{"dimension":0,"palette":3,"torsion":18,"pins":[[0,0],[0,1],[0,2],[0,3]],"flats":24},{"dimension":0,"palette":3,"torsion":18,"pins":[[0,0],[0,3],[0,7],[0,14]],"flats":24},{"dimension":0,"palette":3,"torsion":18,"pins":[[0,0],[0,3],[0,8],[0,13]],"flats":24},{"dimension":1,"palette":4,"torsion":1,"pins":[[-3,0],[-2,0],[-1,0],[0,0]],"flats":150},{"dimension":1,"palette":4,"torsion":2,"pins":[[-1,0],[-1,1],[0,0],[0,1]],"flats":12},{"dimension":1,"palette":4,"torsion":6,"pins":[[-1,0],[-1,1],[0,0],[0,1]],"flats":156},{"dimension":1,"palette":4,"torsion":12,"pins":[[-2,0],[-1,1],[-1,11],[0,0]],"flats":108}]')
R=fmpz_mpoly_ctx.get(('t','v','w'))
t,v,w=R.gens()
PAIRS=list(combinations(range(6),2))
TRIPLES=list(combinations(range(6),3))

def charts(model):
    h=model['torsion']
    phi=sum((int(c)*w**i for i,c in enumerate(fmpz_poly.cyclotomic(h))),R.constant(0))
    def red(a):return a%phi
    pins=[(R.constant(0),R.constant(0))]
    e=max(abs(a) for a,b in model['pins'])
    for a,b in model['pins']:
        pins.append((red(t**(e+a)*w**(b%h)),red(t**(e-a)*w**((-b)%h))))
    def edge(P,Q):return red((P[0]-Q[0])*(P[1]-Q[1]))
    reps={}
    for i,j in combinations(range(5),2):
        P,Q=pins[i],pins[j]
        key=str(edge(P,Q))
        if key not in reps:reps[key]=(P[0]-Q[0],P[1]-Q[1])
    assert len(reps)==model['palette']
    if model['dimension']==0:
        yield 'plane',pins+[(t,v)],phi
        return
    for i,(x,y) in enumerate(pins):
        for k,(a,b) in enumerate(reps.values()):
            yield f'circle-{i}-{k}',[(red(v*X),red(v*Y)) for X,Y in pins]+[(red(v*x+a*v*v),red(v*y+b))],phi
    for i,j in combinations(range(5),2):
        (x,y),(X,Y)=pins[i],pins[j]
        A,B,C=Y-y,X-x,red(X*Y-x*y)
        assert red(B)
        yield f'axis-{i}-{j}',[(red(B*a),red(B*b)) for a,b in pins]+[(red(B*v),red(C-A*v))],phi

def six(P,H,p):
    def norm(x):return x[0]*x[1]%p
    def dist(a,b):return (a[0]-b[0])*(a[1]-b[1])%p
    def line(i,j):
        x,y=P[i];X,Y=P[j]
        return ((Y-y)%p,(X-x)%p,(X*Y-x*y)%p)
    bank=set()
    def accept(T):
        if T not in P and len(H|{dist(T,U) for U in P})<=8:bank.add(T)
    old=tuple(sorted(H))
    for i,j,k in TRIPLES:
        a,b,c=line(i,j);d,e,f=line(i,k)
        det=(a*e-b*d)%p
        if not det:continue
        iv=pow(det,-1,p);ae=e*iv%p;bb=-b*iv%p;dd=-d*iv%p;aa=a*iv%p
        def recover(u,vv):
            return ((ae*u+bb*vv)%p,(dd*u+aa*vv)%p)
        if len(H)==7:accept(recover(c,f))
        for h,g,s in product(old,repeat=3):accept(recover(c+h-g,f+h-s))
        if len(H)==8:break
    B=sorted(bank)
    spokes=[frozenset(dist(T,U) for U in P)-H for T in B]
    edges=[[dist(T,U) for U in B[:i]] for i,T in enumerate(B)]
    best=0;nodes=0
    def dfs(chosen,available,extra):
        nonlocal best,nodes
        best=max(best,len(chosen));nodes+=1
        for idx,i in enumerate(available):
            if len(chosen)+len(available)-idx<=best:break
            new=extra|spokes[i]|({edges[i][j] for j in chosen}-H)
            if len(new)>8-len(H):continue
            tail=[j for j in available[idx+1:] if len(new|spokes[j]|({edges[j][i]}-H))<=8-len(H)]
            dfs(chosen+(i,),tail,new)
    dfs((),list(range(len(B))),frozenset())
    return len(B),nodes,6+best

def project(index,name,S,phi,p,rng):
    h=MODELS[index]['torsion']
    roots=(pow(g,(p-1)//h,p) for g in range(1,p))
    root=next(y for y in roots if all(pow(y,j,p)!=1 for j in range(1,h)))
    for trial in range(20):
        a,b=rng.randrange(2,p),rng.randrange(2,p)
        ev=lambda F:int(F(a,b,root))%p
        P=[(ev(x),ev(y)) for x,y in S]
        H={(P[i][0]-P[j][0])*(P[i][1]-P[j][1])%p for i,j in PAIRS}
        if 0 in H or len(H)<7:continue
        col=[];bad=False
        for i,j,k in TRIPLES:
            x,y=P[i];X,Y=P[j];u,vv=P[k]
            if ((X-x)*(vv-y)-(Y-y)*(u-x))%p:continue
            (x,y),(X,Y),(u,vv)=S[i],S[j],S[k]
            if ((X-x)*(vv-y)-(Y-y)*(u-x))%phi:
                bad=True;break
            col.append((i,j,k))
        if bad:continue
        base=dict(model=index,h=h,chart=name,p=p,t=a,v=b,w=root,colors=len(H),collinear=col)
        if len(H)>8:return dict(**base,outcome='excess')
        if any(all(tuple(s) in col for s in combinations(q,3)) for q in combinations(range(6),4)):
            return dict(**base,outcome='four-collinear')
        size,nodes,cap=six(P,H,p)
        return dict(**base,outcome='graded',bank=size,nodes=nodes,cap=cap)
    raise ValueError((index,name,'no good sample'))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',required=True);args=ap.parse_args()
    p=next(x for x in range(1000081,1100000,180) if fmpz(x).is_prime())
    assert p%180==1
    rng=random.Random(132064)
    data=[]
    for index,model in enumerate(MODELS):
        for name,S,phi in charts(model):
            data.append(project(index,name,S,phi,p,rng))
        print(index,Counter(r['outcome'] for r in data if r['model']==index),flush=True)
    Path(args.out).write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('counts',len(data),Counter(r.get('cap',r['outcome']) for r in data))
if __name__=='__main__':main()
