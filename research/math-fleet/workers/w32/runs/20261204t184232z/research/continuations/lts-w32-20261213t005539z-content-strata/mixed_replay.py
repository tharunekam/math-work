import itertools, math, json
from collections import defaultdict

CASES=[
 ([(2,1),(5,3)],[(3,2),(13,3)],2),
 ([(2,3),(5,3),(101,1)],[(3,2),(13,3),(109,1)],1),
 ([(7,3),(17,3)],[(11,3),(29,3)],2),
 ([(2,5),(3,3),(5,3)],[(7,3),(13,3),(17,1)],1),
 ([(3,4),(5,3),(101,2)],[(7,2),(13,3),(109,2)],2),
 ([(2,1),(17,2),(29,1)],[(3,2),(37,2),(41,1)],2),
 ([(5,1),(101,1),(1009,1)],[(13,1),(109,1),(1013,1)],1),
 ([(2,3),(3,2),(29,3),(1009,1)],[(7,3),(37,3),(1013,1)],2),
]

def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def norm(z): return z[0]**2+z[1]**2
def power(z,k): return product([z]*k)
def product(zs):
    z=(1,0)
    for w in zs: z=mul(z,w)
    return z

def gp(p): return next((a,b) for a in range(1,math.isqrt(p)+1) for b in [math.isqrt(p-a*a)] if a*a+b*b==p)
def mod(F): return math.prod(p**k for p,k in F)
def options(p,k):
    if p==2: return [power((1,1),k)]
    if p%4==3: return [(p**((k+1)//2),0)]
    a,b=gp(p)
    out=[mul(power((a,b),j),power((a,-b),k-j)) for j in range(k+1)]
    return out+([(p**((k+1)//2),0)] if k%2 else [])

def candidates(F,h,limit):
    P=mod(F);seen={}
    for factors in itertools.product(*(options(p,k) for p,k in F)):
        z=product(factors)
        for x,y in itertools.product(range(-h,h+1),repeat=2):
            if not 0<x*x+y*y<=h*h: continue
            a,b=mul(z,(x,y))
            assert norm((a,b))%P==0
            if norm((a,b))>=P*limit: continue
            orbit=[(a,b),(-b,a),(-a,-b),(b,-a)]
            seen[min(f'{u},{v}' for u,v in orbit)]=orbit
    return [seen[k] for k in sorted(seen)]

def sample(orbits,n,seed):
    orbits=list(orbits)
    for i in range(len(orbits)-1,0,-1):
        seed=(1664525*seed+1013904223)&0xffffffff
        j=seed%(i+1);orbits[i],orbits[j]=orbits[j],orbits[i]
    return list(itertools.chain.from_iterable(orbits[:n]))

def gaussian_v(z,w):
    n=norm(w);v=0
    while True:
        a,b=mul(z,(w[0],-w[1]))
        if a%n or b%n: return v
        z=a//n,b//n;v+=1

def residual(z,P): return P//math.gcd(P,math.gcd(*z)**2)
def tag(z,F):
    vals=[]
    for p,k in F:
        if p%4!=1: continue
        a,b=gp(p);x=gaussian_v(z,(a,b));y=gaussian_v(z,(a,-b))
        lo=max(0,2*(k-y));hi=min(2*k,2*x);assert lo<=hi
        vals.append((p,min(hi,max(lo,k))))
    return vals

def run():
    rows=[];witnesses={}
    for ci,(F,G,h) in enumerate(CASES):
        P,Q=mod(F),mod(G);limit=min(P,Q)
        C,D=candidates(F,h,limit),candidates(G,h,limit);n0=min(len(C),len(D),96)
        U,V=sample(C,n0,12345),sample(D,n0,67890);n=len(U)
        A=[(Q*x,Q*y) for x,y in U];B=[(P*x,P*y) for x,y in V]
        assert len(U)==len(V)==len(set(U))==len(set(V)) and not set(A)&set(B)
        tagsU,tagsV=[tag(a,F) for a in U],[tag(b,G) for b in V]
        RU,RV=[residual(a,P) for a in U],[residual(b,Q) for b in V];M=max(RU+RV)
        r2=max([norm(a)//P for a in U]+[norm(b)//Q for b in V])
        rowsA=[defaultdict(list) for _ in U];rowsB=[defaultdict(list) for _ in V]
        palette=set();g=0
        for i,(a,b) in enumerate(A):
            for j,(x,y) in enumerate(B):
                L,e=divmod((a-x)**2+(b-y)**2,P*Q);assert e==0 and L>0
                palette.add(L);g=math.gcd(g,L);rowsA[i][L].append(j);rowsB[j][L].append(i)
        pairs=half_pairs=loss2=cliques=max_fiber=max_pin_fiber=radial_pins=0
        for side,Us,Vs,P1,Q1,Rs,Ts,fs in [('A',U,V,P,Q,RU,tagsV,rowsA),('B',V,U,Q,P,RV,tagsU,rowsB)]:
            for i,row in enumerate(fs):
                maxf=max(map(len,row.values()));max_fiber=max(max_fiber,maxf)
                if Rs[i]==M:max_pin_fiber=max(max_pin_fiber,maxf)
                radial_pins+=any(len({norm(Vs[j]) for j in f})>1 for f in row.values())
                star=Rs[i]//math.gcd(Rs[i],2)
                for label,f in row.items():
                    m=len(f)
                    if m<2:continue
                    cliques+=1;ds=ss=1;t=m*(m-1)//2
                    for j,k in itertools.combinations(f,2):
                        D2=math.prod(p**abs(a-b) for (p,a),(q,b) in zip(Ts[j],Ts[k]));sec=norm((Vs[j][0]-Vs[k][0],Vs[j][1]-Vs[k][1]))
                        assert sec%star==0 and D2*sec*sec>=(star*Q1)**2
                        half=not math.isqrt(D2)**2==D2;loss=sec%Rs[i]!=0
                        half_pairs+=half;loss2+=loss;pairs+=1;ds*=D2;ss*=sec
                        if half or loss:
                            name='half_tag' if half else 'factor_two'
                            witnesses.setdefault(name,dict(case=ci,side=side,P=P1,Q=Q1,pin=Us[i],b=Vs[j],bprime=Vs[k],pin_residual=Rs[i],tags_b=Ts[j],tags_bprime=Ts[k],normalized_label=label,physical_squared_distance=P1*Q1*label,secant_norm=sec,D_squared=D2,radial_b=norm(Vs[j])//Q1,radial_bprime=norm(Vs[k])//Q1))
                    assert ss<=m**m*(Q1*r2)**t and ds*ss*ss>=(star*Q1)**(2*t)
        rows.append(dict(n=n,edges=n*n,K=len(palette),gcd=g,r2=r2,halfPoints=sum(any(a%2 for p,a in t) for t in tagsU+tagsV),pairs=pairs,halfPairs=half_pairs,cliques=cliques,loss2=loss2,maxFiber=max_fiber,maxPinFiber=max_pin_fiber,radialPins=radial_pins))
    return dict(rows=rows,witnesses=witnesses)

if __name__=='__main__': print(json.dumps(run(),indent=2))
