"""Finite-field certificates for five full regular prime polygons in GP 2p-site sets."""
from collections import Counter
from math import isqrt


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def verify(n,q,w,delta):
    assert prime(n) and prime(q) and q!=2 and (q-1)%n==0
    assert w!=1 and pow(w,n,q)==1
    h=(n-1)//2
    traces=[(pow(w,j,q)+pow(w,-j,q))%q for j in range(h+1)]
    old={(2-t)%q for t in traces[1:]}
    assert traces[0]==2 and len(set(traces))==h+1
    assert len(old)==h and not old.intersection({0,1})
    squares={a*a%q:a for a in range((q+1)//2)}
    assert len(squares)==(q+1)//2 and delta not in squares
    # a+b*sqrt(delta) is encoded as a+q*b for 0<=a,b<q.
    def add(u,v):
        return (u%q+v%q)%q + q*((u//q+v//q)%q)
    def scale(s,u):
        return (s*(u%q))%q + q*((s*(u//q))%q)
    def mul(u,v):
        a,b=u%q,u//q
        c,d=v%q,v//q
        return (a*c+delta*b*d)%q + q*((a*d+b*c)%q)
    def sqrt_base(d):
        if d in squares:
            return squares[d]
        return q*squares[d*pow(delta,-1,q)%q]
    def spoke(u,t):
        return add(1,add(mul(u,u),scale(-t,u)))

    radii=set()
    for j,t in enumerate(traces):
        for k,v in enumerate(traces[1:],1):
            c=(2-v)%q
            disc=(t*t-4*(1-c))%q
            u=sqrt_base(disc)
            assert mul(u,u)==disc
            for sign in (-1,1):
                radius=scale(pow(2,-1,q),add(t,scale(sign,u)))
                assert spoke(radius,t)==c and radius!=0
                if radius==1:
                    assert j==k and t!=2
                else:
                    radii.add(radius)
    assert len(radii)>0
    owners={}
    totals=Counter()
    for u in sorted(radii):
        spokes={spoke(u,t) for t in traces}
        fresh=frozenset(spokes-old)
        assert len(fresh)==h and fresh not in owners
        owners[fresh]=u
        enlarged=old | spokes | {scale(c,mul(u,u)) for c in old}
        totals[len(enlarged)]+=1
    assert min(totals)>=n
    print('order',n,'prime',q,'root',w,'nonresidue',delta,'candidate radii',len(radii),
          'distinct fresh palettes',len(owners),'union sizes',sorted(totals.items()))


if __name__=='__main__':
    for row in [(11,10099,792,2),(13,10037,5992,2),(17,10099,4343,2),
                (19,10223,2301,5),(23,10259,4778,2)]:
        verify(*row)
