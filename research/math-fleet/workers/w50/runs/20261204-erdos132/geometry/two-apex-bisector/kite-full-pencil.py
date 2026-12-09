"""Good quadratic fiber on a generic kite with a fully marked fifth site."""
import json,runpy,sys
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly
home=Path(__file__).resolve().parent
rim=home.parent/'center-four-rim'
trial=runpy.run_path(str(rim/'one-relation-trial.py'))
ctx=fmpz_mpoly_ctx.get(('a','b','x'));axis_a,axis_b,x=ctx.gens()
Z=ctx.constant(0);I=ctx.constant(1)
def exam(p,alpha,beta,xi):
    red=lambda f:f
    ev=lambda f:int(f(alpha,beta,xi))%p
    def add(A,B):return tuple(red(a+b) for a,b in zip(A,B))
    def sub(A,B):return tuple(red(a-b) for a,b in zip(A,B))
    def mul(A,B):return tuple(red(sum((A[k]*B[i-k] for k in range(i+1)),Z)) for i in range(3))
    def sc(u,A):return tuple(red(u*a) for a in A)
    def C(a):return (a,Z,Z)
    zero=C(Z);Y=(Z,I,Z)
    P=[(Z,Z),(2*I,2*I),(I+axis_a,I-axis_a),(I+axis_b,I-axis_b)]
    H=[]
    def diff(a,b):return red((a[0]-b[0])*(a[1]-b[1]))
    for a,b in combinations(P,2):
        v=C(diff(a,b))
        if v not in H:H.append(v)
    assert len(H)==4
    Pairs=[(C(a),C(b)) for a,b in P]+[(C(x),Y)]
    def dist(A,B):return mul(sub(A[0],B[0]),sub(A[1],B[1]))
    H.extend([dist(Pairs[-1],U) for U in Pairs[:-1]])
    guard=H+[sub(a,b) for a,b in combinations(H,2)]
    assert all(any(g) and not g[2] for g in guard)
    # The base left endpoint is the origin in the chosen translated split coordinates.
    (u,v),(s,t)=P[1],P[2]
    D=red(v*s-u*t);assert ev(D)
    H2=[sc(D*D,T) for T in H]
    scaled=[(sc(D,a),sc(D,b)) for a,b in Pairs]
    true_all=0;passes=defaultdict(int);attempts=Counter()
    K=trial['R'](p)
    def val(q,j):
        a,b,c=q
        return K.add(a,K.mul(j,K.add(b,K.scale(j,c))))
    G=[tuple(map(ev,g)) for g in guard]
    def allowed(q,z):
        for g,(a,b,c) in zip(guard,G):
            if val((a,b,c),z):continue
            if not b:raise ArithmeticError('guard content vanished')
            a0,a1,a2=q;u,v,_=g
            if q[2]:resultant=red(a0*v*v-a1*u*v+a2*u*u)
            else:resultant=red(a0*v-a1*u)
            if resultant:raise ArithmeticError('accidental guard collision')
            if q[2] and ev(a1)**2%p==(4*ev(a2)*ev(a0))%p and red(a1*a1-4*a0*a2):
                raise ArithmeticError('accidental branch merger')
            return False
        return True
    for ia,ib,ic in product(range(8),repeat=3):
        f=add(sub(H[ia],H[ib]),C(red(u*v)));g=add(sub(H[ia],H[ic]),C(red(s*t)))
        T=(sub(sc(s,f),sc(u,g)),sub(sc(v,g),sc(t,f)))
        norm=sub(dist(T,scaled[0]),H2[ia])
        groups=[[norm]]
        for j in (3,4):
            d=dist(T,scaled[j]);groups.append([sub(d,hue) for hue in H2])
        carrier=next((a for a in groups if all(any(q) for q in a)),None)
        if carrier is None:true_all+=1;continue
        data=[[tuple(map(ev,q)) for q in a] for a in groups]
        ok=set()
        for q in carrier:
            deg=next(k for k in (2,1,0) if q[k])
            a,b,c=map(ev,q)
            if not (a,b,c)[deg]:raise ArithmeticError('lost carrier leading coefficient')
            attempts[deg]+=1
            rr=K.roots(c,b,a) if deg==2 else ([-a*pow(b,-1,p)%p] if deg==1 else [])
            for z in rr:
                if z in ok or not allowed(q,z):continue
                if all(any(not val(r,z) for r in gs) for gs in data):ok.add(z)
        for z in ok:passes[z]+=1
    largest=max(passes.values(),default=0)
    return dict(p=p,axis_a=alpha,axis_b=beta,split_x=xi,universal_words=true_all,
        carrier_degrees=dict(attempts),viable_fibers=len(passes),max_additional_words=largest,
        order_bound=5+true_all+largest,word_histogram=dict(Counter(passes.values())))

if __name__=='__main__':
    from random import Random
    rng=Random(132421)
    for attempt in range(20):
        values=[rng.randrange(3,1000003) for _ in range(3)]
        try:result=exam(1000003,*values);break
        except ArithmeticError:continue
    else:raise ArithmeticError('no good residue')
    Path(sys.argv[1]).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(result)
