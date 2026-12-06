from math import gcd
from itertools import combinations
from collections import Counter, defaultdict
from random import Random

def field(n):
    Q=1<<n; M=Q-1
    for p in range(Q+1,2*Q,2):
        e=[1]; x=2
        while x not in (0,1) and len(e)<M:
            e.append(x); x<<=1
            if x&Q: x^=p
        if x==1 and len(e)==M and len(set(e))==M:
            return p,e,{x:i for i,x in enumerate(e)}
    raise ValueError(n)

def replay():
    rng=Random(401119); tests=0; pair_checks=0; orbit_checks=0; free_orbits=0
    new_rejections=[]; old_rejections=0
    for m in range(2,8):
        q=1<<m; Q=q*q; M=Q-1; p,e,lg=field(2*m)
        def pw(x,d): return 0 if x==0 else e[lg[x]*d%M]
        def div(x,y): return 0 if x==0 else e[(lg[x]-lg[y])%M]
        ground=[0]+e[::q+1]; torus=e[::q-1]
        def conj(x): return pw(x,q)
        def tr(x): return x^conj(x)
        units=[d for d in range(1,M) if gcd(d,M)==1]
        invol=[d for d in units if d*d%M==1]
        ds=sorted(set(invol+rng.sample(units,min(40,len(units)))))
        for d in ds:
            a,b,c,t=gcd(d-1,q-1),gcd(d+1,q-1),gcd(d-1,q+1),gcd(d+1,q+1)
            A=[x for x in ground if pw(x,d)==x]
            H=[x for x in ground[1:] if pw(x,d)==pw(x,-1)]
            I={pw(x,1-d) for x in ground[1:]}
            def norm(x,y): return min(div(x,x^y),div(y,x^y))
            K={norm(x,y) for x,y in combinations(A,2)}
            S={norm(x,pw(x,-1)) for x in H if x!=1}
            assert len(K)==(a+1)//2 and len(S)==(b-1)//2 and not K&S
            all_selected=K|S; sums=[]; hist=[]
            for order,dd in [(c,d),(t,q*d)]:
                U=[u for u in torus if u!=1 and pw(u,dd)==u]
                counts=Counter(pw(tr(u),a) for u in U if u<pw(u,-1))
                assert sum(counts.values())==(order-1)//2
                sums.append(sum(k*(k-1) for k in counts.values())); hist.append(counts)
                groups=defaultdict(list)
                for x in e:
                    if pw(x,dd)==x and tr(x): groups[tr(x)].append(x)
                for r,pts in groups.items(): assert len(pts)==2*counts[pw(r,a)]
                selected={norm(x,y) for pts in groups.values() for x,y in combinations(pts,2)}
                assert len(selected)==sum(k*(2*k-1) for k in counts.values())
                assert not all_selected&selected; all_selected|=selected
            assert 2*len(all_selected)==a+b+c+t-2+4*sum(sums)
            assert all(pw(x,d)^pw(x^1,d) in I for x in all_selected)
            bins=Counter(pw(x,d)^pw(x^1,d) for x in all_selected)
            if a+b+c+t-2+4*sum(sums)>4*len(I): assert max(bins.values())>=3
            if a+b+c+t-2>4*len(I): old_rejections+=1
            elif a+b+c+t-2+4*sum(sums)>4*len(I): new_rejections.append((m,d,a,b,c,t,sum(sums)))
            pair_checks+=len(all_selected); tests+=1
            if d in invol:
                f=[pw(x,d) for x in range(Q)]; g=[conj(x) for x in range(Q)]
                for r in ground[1:]:
                    P={x for x in range(Q) if x<(x^r) and f[x]^f[x^r]==r}
                    def act(h,x): return min(h[x],h[x^r])
                    C={x for x in P if act(g,x)==x}; F={x for x in P if act(f,x)==x}
                    CF={x for x in P if act(g,act(f,x))==x}
                    assert C&F==C&CF==F&CF
                    union=C|F|CF; rest=P-union
                    assert len(P)==len(C)+len(F)+len(CF)-2*len(C&F)+len(rest)
                    assert len(rest)%4==0
                    while rest:
                        x=next(iter(rest)); orbit={x,act(g,x),act(f,x),act(g,act(f,x))}
                        assert len(orbit)==4 and orbit<=rest
                        free_orbits+=1; rest-=orbit
                    kk=sum(x<(x^r) and (x^r) in A for x in A)
                    hh=sum(x<pw(x,-1) and pw(x^pw(x,-1),a)==pw(r,a) for x in H if x!=1)
                    lower=kk+hh+sum(h[pw(r,a)] for h in hist)
                    assert lower<=len(P)
                    orbit_checks+=1
        print(m,hex(p),len(ds),len(invol))
    assert (tests,pair_checks,orbit_checks,free_orbits,old_rejections)==(241,27015,2432,0,37)
    assert new_rejections==[(4,52,3,1,17,1,8),(4,67,3,1,1,17,8),(6,2692,9,1,13,1,6)]
    print(tests,pair_checks,orbit_checks,free_orbits,old_rejections,new_rejections)

if __name__=='__main__': replay()
