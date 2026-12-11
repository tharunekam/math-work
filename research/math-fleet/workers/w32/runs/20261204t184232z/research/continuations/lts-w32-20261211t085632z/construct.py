"""Research only. Exact balanced Gaussian masks; standard-library implementation."""
import itertools as it, math, json, sys
from collections import Counter
from pathlib import Path

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k): return a[0]*k,a[1]*k
def conj(a): return a[0],-a[1]
def norm(a): return a[0]**2+a[1]**2
def prod(xs):
    z=(1,0)
    for x in xs: z=mul(z,x)
    return z
def sumz(xs):
    z=(0,0)
    for x in xs: z=add(z,x)
    return z
def crt(vals,mods):
    x,M=0,1
    for a,p in zip(vals,mods):
        x+=M*((a-x)*pow(M,-1,p)%p); M*=p
    return x-M if 2*x>M else x

def small_split(k,excluded):
    out=[]; p=5
    while len(out)<k:
        if p not in excluded and all(p%d for d in range(2,math.isqrt(p)+1)):out.append(p)
        p+=4
    return out

def root_small(p): return next(x for x in range(1,p) if x*x%p==p-1)

def buffers(b,lower):
    # Proth primes P=h*2^s+1, h odd <2^s; a^(P-1)/2=-1 certifies prime.
    # Same exponent, bounded ratio among this finite selection.
    s=max(5,lower.bit_length()+5)
    found=[]
    while len(found)<b:
        for h in range(1,min(2**s,20000),2):
            p=(h<<s)+1
            if any(p%d==0 for d in range(3,101,2)):continue
            for a in (3,5,7,11,13,17,19,23,29,31,37):
                if pow(a,(p-1)//2,p)==p-1:
                    root=pow(a,(p-1)//4,p); assert root*root%p==p-1
                    found.append((p,root,h,s,a)); break
            if len(found)==b:return found
        s+=1;found=[]
    return found

def factor(p,root):
    # Euclidean reduction / Cornacchia with chosen split root.
    a,b=p,root
    while b*b>p:a,b=b,a%b
    c=math.isqrt(p-b*b);assert b*b+c*c==p
    z=(b,c)
    if (b+root*c)%p:z=conj(z)
    assert (z[0]+root*z[1])%p==0
    return z

def ev(z,r,p):return (z[0]+r*z[1])%p

def near(a,u):
    t=mul(a,conj(u)); n=norm(u)
    # nearest integers, no floating point
    return sub(a,mul(u,tuple((2*x+n)//(2*n) for x in t)))

def witness(q,Q0,k,aux):
    roots=[root_small(p) for p in aux]
    mods=[Q0]+aux
    gam=[]
    for j in range(k):
        x=crt([1]+[pow(2,-1,p) if i==j else 1 for i,p in enumerate(aux)],mods)
        y=crt([0]+[-pow(2*r,-1,p) if i==j else 0 for i,(p,r) in enumerate(zip(aux,roots))],mods)
        gam.append((x,y))
    z=[scale(prod(conj(g) if i==j else g for i,g in enumerate(gam)),-1) for j in range(k)]
    assert len({norm(t) for t in z})==1 and len(set(z))==k
    w=[]
    for x,y in z:
        assert (x+1)%Q0==0 and y%Q0==0
        w.append(((x+1)//q,y//q))
    r=k//2
    ix=list(it.combinations(range(k),r)); iy=list(it.combinations(range(k),r+1))
    A=[sumz(w[j] for j in I) for I in ix];B=[sumz(w[j] for j in J) for J in iy]
    assert len(set(A))==len(A)==len(B)==len(set(B))
    local={norm(add((1,0),scale(sub(x,y),q))) for x in A for y in B}
    assert len(local)>=2**(k-1)
    label=norm(z[0]); degree=r+1
    assert all(sum(norm(add((1,0),scale(sub(x,y),q)))==label for y in B)>=degree for x in A)
    assert all(sum(norm(add((1,0),scale(sub(x,y),q)))==label for x in A)>=degree for y in B)
    return dict(q=q,z=z,w=w,A=A,B=B,ix=ix,iy=iy,label=label,local=len(local))

def construct(R,S,b,k,mode="moderate"):
    r0=len(R)+len(S); m=2**(r0+b); Q0=math.prod(R+S); rs=[math.prod(R),math.prod(S)]
    aux=small_split(k,set(R+S)); W=[witness(q,Q0,k,aux) for q in rs]; N=len(W[0]['A']); n=m*N
    assert all(len(w['A'])==N for w in W)
    L=1+2*N*b+m*N*N
    # |raw point| <= Q*cap; use an intentionally crude integral cap.
    cap=max(q*(3+Q0*L+sum(abs(x)+abs(y) for x,y in w['w'])) for q,w in zip(rs,W))
    # Buffer product is about cap^2 in moderate mode, about cap^b in separated mode.
    # In moderate mode the physical diameter lies well above each majority-pair product squared
    # for b=3, while the full period remains much larger.
    lower=cap*100 if mode=="separated" else 1 << ((2*cap.bit_length()+b-1)//b)
    buf=buffers(b,max(lower,L,max(R+S+aux)))
    ps=R+S+[x[0] for x in buf]; roots=[root_small(p) for p in R+S]+[x[1] for x in buf]
    factors=[factor(p,t) for p,t in zip(ps,roots)]; Q=math.prod(ps)
    assert Q>=max(x[0]**2 for x in buf)
    Aall=[];Ball=[];groups=[]; seenB=set()
    for h in it.product((0,1),repeat=len(ps)):
        typ=h[r0]; d=W[typ]; q=d['q']; other=Q0//q
        selected=[conj(g) if bit else g for g,bit in zip(factors,h)]
        selected_roots=[-t if bit else t for t,bit in zip(roots,h)]
        inside=[i for i,p in enumerate(ps) if q%p==0]; outside=[i for i,p in enumerate(ps) if q%p]
        U=prod(selected[i] for i in inside); Vout=prod(mul(selected[i],selected[i]) for i in outside); V=mul(U,Vout)
        assert norm(U)==q and norm(V)==Q*Q//q
        x=crt([-pow(ev(conj(U),selected_roots[i],ps[i]),-1,ps[i]) for i in inside],[ps[i] for i in inside])
        w0=near((x,0),U)
        # At other main-block primes all subset offsets vanish. Avoid only two residues.
        oi=[i for i in outside if i<r0]
        ell0=crt([next(e for e in range(ps[i]) if ev(add(w0,scale(U,e)),-selected_roots[i],ps[i]) and ev(add(scale(add(w0,scale(U,e)),q),U),-selected_roots[i],ps[i])) for i in oi],[ps[i] for i in oi])%other
        # Each buffer prime excludes <=2N values, since p>L. Prior B equality excludes <=m*N*N.
        for a in range(L):
            ell=ell0+other*a; w=add(w0,scale(U,ell)); C=mul(Vout,scale(w,q))
            A=[add(C,mul(V,add((1,0),scale(s,q)))) for s in d['A']]
            B=[add(C,mul(V,scale(s,q))) for s in d['B']]
            if seenB.intersection(B):continue
            if any(ev(z,-selected_roots[i],ps[i])==0 for i in outside for z in A+B):continue
            break
        else:raise AssertionError('lift exhaustion')
        # Norm support follows from exact local valuations; selected-square check by norm divisibility and component.
        for i,p in enumerate(ps):
            r=selected_roots[i]
            assert all(ev(z,r,p)==0 and ev(z,-r,p)!=0 and norm(z)%(p*p)==0 for z in A)
            if i in inside:
                assert all(x%p==0 and y%p==0 and ev((x//q,y//q),r,p)!=0 for x,y in B)
            else:assert all(ev(z,r,p)==0 and ev(z,-r,p)!=0 and norm(z)%(p*p)==0 for z in B)
        seenB.update(B); Aall+=A;Ball+=B
        groups.append(dict(h=h,type=typ,center=C,V=V,lift=a))
    assert len(set(Aall))==len(set(Ball))==n and not set(Aall)&set(Ball)
    radius2=max(map(norm,Aall+Ball)); assert radius2<=Q*Q*cap*cap<Q**4
    counts=Counter(); reverse=[Counter() for _ in Ball]; mn=n; maxf=0; min_shared=n; local_edges=0
    # Every cross pair, including all mixed group pairs.
    for i,a in enumerate(Aall):
        d=W[groups[i//N]['type']]; V=groups[i//N]['V']; lab=norm(V)*d['label']; row=Counter()
        for j,z in enumerate(Ball):
            s=norm(sub(a,z));row[s]+=1;reverse[j][s]+=1
        counts.update(row); mn=min(mn,len(row));maxf=max(maxf,max(row.values()));min_shared=min(min_shared,row[lab]);local_edges+=sum(norm(sub(a,Ball[j]))==lab for j in range((i//N)*N,(i//N+1)*N))
    revmin=min(map(len,reverse)); revmax=max(max(x.values()) for x in reverse)
    revshared=min(reverse[j][norm(groups[j//N]['V'])*W[groups[j//N]['type']]['label']] for j in range(n))
    assert min_shared>=k//2+1 and revshared>=k//2+1
    assert local_edges>=n*(k//2+1)
    g=math.gcd(*counts); K=len(counts); ub=n*n-m*N*N+sum(w['local'] for w in W)
    assert K<=ub and math.gcd(g,Q)==1
    result=dict(R=R,S=S,b=b,k=k,mode=mode,aux=aux,buffer_certificates=buf,Q=Q,m=m,N=N,n=n,cap=cap,radius2=radius2,gcd=g,palette=K,local_palette=[w['local'] for w in W],upper=ub,forward_min=mn,reverse_min=revmin,forward_max_fiber=maxf,reverse_max_fiber=revmax,min_shared_forward=min_shared,min_shared_reverse=revshared,local_shared_edges=local_edges,global_max_fiber=max(counts.values()),groups=groups,witness=W)
    return result

if __name__=='__main__':
    cases=[([5],[13],3,3),([5],[13],3,5),([5],[13],3,7),([5,17],[101,109],3,3),([5],[13],3,3,"separated"),([5],[13],3,5,"separated")]
    out=[]
    for spec in cases:
        r=construct(*spec);out.append(r)
        print({k:r[k] for k in ('n','k','b','palette','local_palette','upper','gcd','forward_min','reverse_min','min_shared_forward','min_shared_reverse','global_max_fiber')},flush=True)
        Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
