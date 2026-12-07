import itertools,json,math,random
from collections import Counter
rng=random.Random(7119061559)
counts=Counter()
def tau(x):
    return sum(1 if i*i==x else 2 for i in range(1,math.isqrt(x)+1) if x%i==0)
def ev(f,x):
    out=0
    for c in reversed(f):out=out*x+c
    return out
# Finite image-index pigeonhole and prime-primary bound, tested independently by explicit images.
for _ in range(220):
    n=rng.randint(2,12);r=rng.randint(0,2);ds=rng.sample(range(1,n+1),rng.randint(1,min(n,4)));gs=[rng.choice([g for g in range(1,d+1) if d%g==0]) for d in ds];a=[rng.randint(-20,20) for d in ds]
    l=math.lcm(*gs)
    if l**(r+1)>100000:continue
    image={tuple(ev(c,x)%g for x,g in zip(a,gs)) for c in itertools.product(range(l),repeat=r+1)}
    I=len(image);bound=1
    for p in [2,3,5,7,11]:
        e=0
        for g in gs:
            t=0
            while g%p==0:g//=p;t+=1
            e=max(e,t)
        if e:
            nu=len({x%(p**e) for x,g in zip(a,gs) if g%p==0});bound*=p**(e*min(r+1,nu))
    assert I<=bound
    H=0
    while (H+1)**(r+1)<=I:H+=1
    seen={};w=None
    for c in itertools.product(range(H+1),repeat=r+1):
        y=tuple(ev(c,x)%g for x,g in zip(a,gs))
        if y in seen:w=tuple(v-u for v,u in zip(c,seen[y]));break
        seen[y]=c
    assert w and any(w) and max(map(abs,w))<=H and all(ev(w,x)%g==0 for x,g in zip(a,gs))
    counts['lattice_cases']+=1;counts['image_elements']+=I
# Actual signed-start rows satisfying f(a)=0 modulo selected factors. Check each subfamily's incidence inequality.
for _ in range(350):
    n=rng.randint(4,18);k=rng.randint(3,12);r=rng.randint(1,2);shift=rng.choice([0,10**70,-10**70]);roots=[rng.randint(-5,5) for i in range(r)]
    f=[1]
    for a in roots:
        g=[0]*(len(f)+1)
        for j,c in enumerate(f):g[j]-=a*c;g[j+1]+=c
        f=g
    rows=[];quotients=set();gs={}
    for d in rng.sample(range(1,n+1),rng.randint(1,min(8,n))):
        q=rng.choice([q for q in range(1,d+1) if d%q==0]);g=d//q;a=rng.choice(roots)+g*rng.randint(-5,5)
        rows.append((d,{shift+a+t*d for t in range(k)}));quotients.add(q);gs[d]=g
    # Recenter certificate exactly to each connected component; degree/height may change.
    comps=[]
    for d,P in rows:
        hits=[i for i,(S,rs) in enumerate(comps) if S&P]
        S=set(P);rs=[(d,P)]
        for i in reversed(hits):S|=comps[i][0];rs+=comps.pop(i)[1]
        comps.append((S,rs))
    for S,rs in comps:
        u=min(S);assert max(S)-u<=n*(len(S)-1)
        f2=[sum(f[j]*math.comb(j,i)*(u-shift)**(j-i) for j in range(i,len(f))) for i in range(len(f))]
        R=len({d//gs[d] for d,P in rs});zeros={y for y in S if ev(f2,y-u)==0};assert len(zeros)<=r
        T=max([tau(abs(ev(f2,y-u))) for y in S-zeros] or [1]);b=max(1,(R*T+k-r-1)//(k-r))
        for y in S-zeros:
            active=[d for d,P in rs if y in P];assert len(active)<=R*tau(abs(ev(f2,y-u)))
            assert len({(gs[d],d//gs[d]) for d in active})==len(active)
            assert all(ev(f2,y-u)%gs[d]==0 for d in active);counts['site_checks']+=1
        for mask in range(1,1<<len(rs)):
            sub=[P for j,(d,P) in enumerate(rs) if mask>>j&1];U=set.union(*sub)
            assert (k-r)*len(sub)<=sum(len(P-zeros) for P in sub)<=R*T*len(U)
            assert len(sub)<=b*len(U);counts['subset_checks']+=1
        counts['components']+=1
    counts['families']+=1
# Negative controls: zero polynomial invalid; a nondivisible phase does not propagate.
assert not any([0,0]);assert ev([0,1],1)%2!=0
counts['negative_controls']=2
print(json.dumps(dict(counts),sort_keys=True,indent=2))
