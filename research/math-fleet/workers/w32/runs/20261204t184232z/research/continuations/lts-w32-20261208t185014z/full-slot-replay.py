import math,itertools,collections,json
P=((5,13,17),(101,109,113)); factors={5:(2,1),13:(3,2),17:(4,1),101:(10,1),109:(10,3),113:(8,7)}
primes=sum(P,());q=math.prod(primes);T=8192

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a):return a[0]**2+a[1]**2
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def conj(a):return a[0],-a[1]
def prod(xs):return math.prod(xs)
def z(a):return math.gcd(q,*a)
C=set()
for flip in itertools.product(*[(-1,*block) for block in P]):
    ori={p:conj(factors[p]) if p in flip else factors[p] for p in primes}
    base=(1,0)
    for f in ori.values():base=mul(base,f)
    for fs in itertools.product(*P):
        a=base
        for p in fs:a=mul(a,conj(ori[p]))
        R=math.isqrt(T//prod(fs))
        for x,y in itertools.product(range(-R,R+1),repeat=2):
            if 0<x*x+y*y<=T//prod(fs):C.add(mul(a,(x,y)))
assert all(0<norm(a)<=q*T and norm(a)%q==0 and all(any(z(a)%p==0 for p in block) for block in P) for a in C)

def run(n,center):
    ranked=sorted(C,key=lambda a:(norm(sub(a,center)),a))
    A=[a for a in ranked if sum(a)%2==0][:n];B=[a for a in ranked if sum(a)%2==1][:n]
    assert len(A)==len(B)==n and not set(A)&set(B)
    Pset={norm(sub(a,b)) for a in A for b in B}
    assert all(all(any(d%p==0 for p in block) for block in P) for d in Pset)
    counts=collections.Counter(); minrow=n; maxfib=0; energies=[]
    for X,Y in ((A,B),(B,A)):
        for a in X:
            groups=collections.defaultdict(list)
            for b in Y:groups[norm(sub(a,b))].append(b)
            minrow=min(minrow,len(groups));maxfib=max(maxfib,max(map(len,groups.values())))
            energies.append(sum(len(f)*(len(f)-1) for f in groups.values()))
            for f in groups.values():
                for b,c in itertools.combinations(f,2):
                    d=math.gcd(z(b),z(c)); dx,dy=sub(b,c);g=math.gcd(dx,dy);v=(dx//g,dy//g);h=a[0]*v[0]+a[1]*v[1];M=norm(v)
                    G=math.prod(p for p in primes if h%p);F=math.prod(p for p in primes if h%p==0 and M%p)
                    assert g%G==0 and math.gcd(d,G)==1 and g//G%d==0
                    assert (g//G)**2 * M//(q//(F*G))<=4*F*T//G # floor equivalent
                    counts[d]+=2
    common=math.gcd(*(z(a) for a in A+B)); types=[len({z(a) for a in X}) for X in (A,B)]
    # actual maximum pinned energy on each divisor submask via direct histogram
    return dict(n=n,center=center,K=len(Pset),gcd=math.gcd(*Pset),common_full=common,min_Z=min(z(a) for a in A+B),types=types,min_row=minrow,max_fiber=maxfib,total_energy=sum(energies),max_energy=max(energies),collision_gcd_hist=sorted(counts.items()),max_height_sq=max(map(norm,A+B)))
result=dict(q=q,T=T,candidates=len(C),rows=[run(n,c) for c in [(0,0),(1234567,2345678)] for n in (96,192,384)])
print(json.dumps(result,indent=2))
