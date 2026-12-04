"""Independent alternate-prime certificate, using F_q[i], i^2=-1."""
from collections import Counter
from math import isqrt

def prime(q):return q>=2 and all(q%k for k in range(2,isqrt(q)+1))

def check(n,q):
    assert prime(n) and prime(q) and q%4==3 and (q-1)%n==0
    w=next(u for a in range(2,q) if (u:=pow(a,(q-1)//n,q))!=1)
    assert pow(w,n,q)==1
    h=n//2
    tr=[(pow(w,j,q)+pow(w,-j,q))%q for j in range(n)]
    C={(2-tr[j])%q for j in range(1,h+1)}
    if len(set(tr))!=h+1 or len(C)!=h or C&{0,1}:return None
    def spoke(u,t):
        a,b=u
        return (1+a*a-b*b-t*a)%q,((2*a-t)*b)%q
    def pair(u,j):
        # The image of two sites on axes 0,j whose signed radii have common
        # residue u. This is the pair scalar expression, before simplifying.
        a,b=u
        return ((2-tr[j])*(a*a-b*b))%q,((2-tr[j])*2*a*b)%q
    old={(c,0) for c in C}
    cand=set()
    for j,t in enumerate(tr[:h+1]):
        mid=t*pow(2,-1,q)%q
        for k in range(1,h+1):
            c=(2-tr[k])%q
            d=(mid*mid-1+c)%q
            a=pow(d,(q+1)//4,q)
            # From Im(r^2-tr+1-c)=b(2a-t), every root is either
            # real or has real coordinate t/2; handle these alternatives.
            if a*a%q==d:
                roots={((mid+a)%q,0),((mid-a)%q,0)}
            else:
                b=pow((-d)%q,(q+1)//4,q)
                assert b*b%q==(-d)%q
                roots={(mid,b),(mid,(-b)%q)}
            for u in roots:
                assert spoke(u,t)==(c,0) and u!=(0,0)
                if u==(1,0):
                    if j!=k or t==2:return None
                else:cand.add(u)
    signatures=set()
    widths=Counter()
    for u in cand:
        s={spoke(u,t) for t in tr}
        fresh=frozenset(s-old)
        if len(fresh)!=h or fresh in signatures:return None
        signatures.add(fresh)
        widths[len(old|s|{pair(u,j) for j in range(1,n)})]+=1
    if min(widths)<n:return None
    return w,len(cand),sorted(widths.items())
if __name__=='__main__':
    for n in (11,13,17,19,23):
        for q in range(20003,300000,4):
            if (q-1)%n or not prime(q):continue
            ans=check(n,q)
            if ans:
                print('n',n,'q',q,'order-n root, radii, enlarged histogram',ans)
                break
        else:raise AssertionError(n)
