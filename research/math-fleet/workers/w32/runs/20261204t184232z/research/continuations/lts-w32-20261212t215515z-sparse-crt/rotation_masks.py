"""Exact integer numerator enumeration of two-color rational rotation masks.
All cross squared distances have denominator Q (proved in accompanying note).
Optimizes actual distinct labels, not a residue proxy. Each move preserves tag and norm.
"""
import itertools, math, random, json, collections, hashlib

def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def norm(a): return a[0]*a[0]+a[1]*a[1]
def prime_factor(p):
    for x in range(1,math.isqrt(p)+1):
        y=math.isqrt(p-x*x)
        if y*y+x*x==p:return (x,y)
    raise ValueError(p)
def tags(ps):
    factors=[mul(prime_factor(p),prime_factor(p)) for p in ps]
    ans=[]
    for signs in itertools.product((-1,1),repeat=len(ps)):
        z=(1,0)
        for f,s in zip(factors,signs):z=mul(z,f if s==1 else conj(f))
        ans.append(z)
    return ans

def pool(R,Q):
    d=collections.defaultdict(list)
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            h=x*x+y*y
            if 0<h<=R*R and math.gcd(h,Q)==1:d[h].append((x,y))
    return dict(sorted(d.items()))

def setup(pa,pb,R,k,seed):
    Q=math.prod(pa+pb);P=math.prod(pa);T=math.prod(pb)
    aa=tags(pa);bb=tags(pb);assert len(aa)==len(bb)
    rho=[[mul(a,conj(b)) for b in bb] for a in aa]
    choices=pool(R,Q);assert len(choices)>=k
    # All tags have the same chosen radius multiset, independent of angle.
    rr=random.Random(seed);radii=sorted(rr.sample(list(choices),k))
    def mask(g,mode):
        return [(i,(choices[h][0] if mode=='canonical' else g.choice(choices[h]))) for i in range(len(aa)) for h in radii]
    def label(a,b):
        i,x=a;j,y=b;w=mul(rho[i][j],mul(x,conj(y)))
        return Q*(norm(x)+norm(y))-2*w[0]
    def cart(a,b):
        i,x=a;j,y=b;u=mul(aa[i],x);v=mul(bb[j],y)
        return (T*u[0]-P*v[0],T*u[1]-P*v[1])
    return Q,P,T,aa,bb,choices,radii,mask,label,cart

def summarize(A,B,Q,label,cart):
    counts=collections.Counter();pin=[];cross=0;different=0;gcd=0
    for a in A:
        row=collections.defaultdict(list)
        for b in B:
            L=label(a,b);assert L>0 and math.gcd(L,Q)==1
            assert norm(cart(a,b))==Q*L
            counts[L]+=1;row[L].append(b);gcd=math.gcd(gcd,L)
        pin.append(len(row));cross+=sum(len({b[0] for b in bs})>1 for bs in row.values())
        different+=sum(len({norm(b[1]) for b in bs})>1 for bs in row.values())
    back=[];crossback=0;diffback=0
    for b in B:
        row=collections.defaultdict(list)
        for a in A:row[label(a,b)].append(a)
        back.append(len(row));crossback+=sum(len({a[0] for a in xs})>1 for xs in row.values());diffback+=sum(len({norm(a[1]) for a in xs})>1 for xs in row.values())
    return dict(K=len(counts),minPinA=min(pin),minPinB=min(back),maxPinA=max(pin),maxPinB=max(back),crossTagA=cross,crossTagB=crossback,crossRadiusA=different,crossRadiusB=diffback,gcd=gcd,largestMultiplicity=max(counts.values()),digest=hashlib.sha256(','.join(map(str,sorted(counts))).encode()).hexdigest())

def improve(A,B,choices,label,seed,sweeps=5):
    A=A[:];B=B[:];rng=random.Random(seed)
    C=collections.Counter(label(a,b) for a in A for b in B)
    moves=0
    for _ in range(sweeps):
        order=[(0,i) for i in range(len(A))]+[(1,i) for i in range(len(B))];rng.shuffle(order);changed=0
        for color,i in order:
            X,Y=(A,B) if color==0 else (B,A)
            tag,z=X[i];old=(tag,z)
            def labels(point):return [label(point,y) if color==0 else label(y,point) for y in Y]
            for l in labels(old):
                C[l]-=1
                if C[l]==0:del C[l]
            best=old;bestL=labels(old);bestcost=len(set(bestL)-C.keys())
            for q in choices[norm(z)]:
                if q==z:continue
                ls=labels((tag,q));cost=len(set(ls)-C.keys())
                if cost<bestcost:best=(tag,q);bestL=ls;bestcost=cost
            X[i]=best;C.update(bestL)
            if best!=old:changed+=1;moves+=1
        if not changed:break
    assert C==collections.Counter(label(a,b) for a in A for b in B)
    return A,B,moves

def run():
    cases=[]
    blocks=[([5,13],[17,29]),([5,13],[101,109]),([5,13,17],[29,37,41]),([5,13,17],[101,109,113])]
    for pa,pb in blocks:
        for R,k in [(5,3),(9,6),(16,12),(24,24)]:
            seed=661+R;Q,P,T,aa,bb,choices,radii,mask,label,cart=setup(pa,pb,R,k,seed)
            rng=random.Random(seed+1);A=mask(rng,'random');B=mask(rng,'random');Ac=mask(rng,'canonical');Bc=mask(rng,'canonical')
            Ao,Bo,moves=improve(A,B,choices,label,seed+2)
            variants=[]
            for name,X,Y in [('random',A,B),('canonical',Ac,Bc),('optimized',Ao,Bo)]:
                variants.append(dict(mode=name,A=X,B=Y,**summarize(X,Y,Q,label,cart)))
            cases.append(dict(pa=pa,pb=pb,R=R,k=k,n=len(A),Q=Q,radii=radii,moves=moves,variants=variants))
            print(pa,pb,R,len(A),[v['K'] for v in variants],[(v['crossRadiusA'],v['crossRadiusB']) for v in variants],moves,flush=True)
    return dict(cases=cases,edges=sum(3*c['n']**2 for c in cases))
if __name__=='__main__':
    out=run();open('rotation_masks_results.json','w').write(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
