import itertools, math, json, collections, sys

BLOCKS = [[1009,1013,1021],[1000033,1000037,1000081]]
PRIMES = [5,13,17]+sum(BLOCKS,[])

def norm(a): return a[0]*a[0]+a[1]*a[1]
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def neg(a): return (-a[0],-a[1])
def conj(a): return (a[0],-a[1])
def prod(a):
    r=(1,0)
    for b in a: r=mul(r,b)
    return r

def factor(p):
    assert p%4==1 and all(p%d for d in range(2,math.isqrt(p)+1))
    for y in range(1,math.isqrt(p)+1):
        x=math.isqrt(p-y*y)
        if x*x+y*y==p: return (x,y)
    raise AssertionError(p)

PI=[factor(p) for p in PRIMES]
Q=math.prod(PRIMES)
def chosen(i,s): return conj(PI[i]) if (s>>i)&1 else PI[i]
def alpha(s,inds=range(len(PRIMES))): return prod(chosen(i,s) for i in inds)
def conflict(s,t): return math.prod(p for i,p in enumerate(PRIMES) if ((s^t)>>i)&1)
def divides(a,b):
    t=mul(conj(a),b); d=norm(a)
    return t[0]%d==t[1]%d==0

def scope(T):
    r=math.isqrt(T)
    vs=[(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if 0<x*x+y*y<=T]
    # Inner mask first, deduplicate using lexicographically smallest word.
    inner={}
    for s in range(8):
        al=alpha(s,range(3))
        for v in vs:
            z=mul(al,v)
            if z[0]>0 or (z[0]==0 and z[1]>0): inner.setdefault(z,(s,v))
    A=[]; B=[]
    for j in range(3):
        macro=(1<<(3+j))|(1<<(6+j))
        g=alpha(macro,range(3,9))
        for z,(s,v) in inner.items():
            b=mul(g,z)
            B.append((b,s|macro,v,j)); A.append((neg(b),s|macro,neg(v),j))
    assert len({a[0] for a in A+B})==len(A)+len(B)
    for z,s,v,j in A+B: assert z==mul(alpha(s),v) and norm(z)==Q*norm(v)
    n=len(B); L=len(inner)
    coverage=0; collisions=0; cross_word_collisions=0; extra_nontrivial=0
    strong_far=0; near_palette=0; max_fiber=0; pins_all_injective=0
    pal=set(); g_all=0; example=None; nontrivial_example=None
    for a,s,u,j in A:
        U=norm(u); rows=collections.defaultdict(list)
        far=0
        for b,t,v,k in B:
            d=norm(sub(a,b))
            assert d==norm(a)+norm(b)-2*(a[0]*b[0]+a[1]*b[1])
            rows[d].append((b,t,v,k)); pal.add(d)
            if conflict(s,t)>4*U*U*T*T: far+=1
            assert all(any(d%p==0 for p in block) for block in BLOCKS)
            coverage+=len(BLOCKS)
        strong_far+=far
        assert far>=n-L
        assert len(rows)>=far
        pins_all_injective+=len(rows)==n
        for d,items in rows.items():
            if len(items)>1:
                max_fiber=max(max_fiber,len(items))
                for (b,t,v,k),(c,t2,v2,k2) in itertools.combinations(items,2):
                    collisions+=1
                    assert k==k2==j
                    cross_word_collisions+=t!=t2
                    assert conflict(s,t)<=4*U*U*T*T and conflict(s,t2)<=4*U*U*T*T
                    iw=[i for i in range(9) if ((s^t)>>i)&1 and not ((t^t2)>>i)&1]
                    ids=[i for i in range(9) if ((t^t2)>>i)&1]
                    W=math.prod(PRIMES[i] for i in iw)
                    D=math.prod(PRIMES[i] for i in ids)
                    P=math.gcd(D,U); E=D//P
                    J=math.prod(PRIMES[i] for i in iw if divides(chosen(i,t),u))
                    z=sub(mul(alpha(t,ids),v),mul(alpha(t2,ids),v2))
                    R=norm(z)
                    dt=math.prod(PRIMES[i] for i in ids if ((s^t)>>i)&1)
                    dt2=D//dt
                    assert R>0 and R%((W//J)*E)==0 and U%(J*P)==0
                    assert (P*norm(v))%dt==0 and (P*norm(v2))%dt2==0
                    assert W<=4*J*P*T<=4*U*T
                    assert W*dt==conflict(s,t) and W*dt2==conflict(s,t2)
                    if E>1 and W>1:
                        extra_nontrivial+=1
                        if nontrivial_example is None: nontrivial_example=dict(U=U,W=W,D=D,J=J,E=E,R=R,dt=dt,dt2=dt2,word=[s,t,t2],u=u,v=v,v2=v2)
                    if t!=t2 and example is None: example=dict(a=a,b=b,c=c,d=d,words=[s,t,t2],u=u,v=v,v2=v2,W=W,D=D,J=J,E=E,R=R)
        near_palette+=len({d for d,items in rows.items() if items[0][3]==j})
    g_all=math.gcd(*pal)
    assert g_all==1
    return dict(T=T,n=n,inner=L,palette=len(pal),gcd=g_all,mixed_pairs=n*n,block_checks=coverage,far_unique_sum=strong_far,near_palette_sum=near_palette,collision_pairs=collisions,cross_word_collision_pairs=cross_word_collisions,nontrivial_joint_checks=extra_nontrivial,maximum_fiber=max_fiber,injective_pins=pins_all_injective,example=example,nontrivial_example=nontrivial_example)

if __name__=='__main__':
    out=dict(primes=PRIMES,gaussian_factors=PI,q=Q,scopes=[scope(T) for T in [9,36,64]])
    print(json.dumps(out,indent=2))
