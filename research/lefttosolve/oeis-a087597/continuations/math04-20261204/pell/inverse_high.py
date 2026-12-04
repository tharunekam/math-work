"""Reconstruct arbitrary signed interior output coefficients from its endpoints and high block."""
import argparse
import json
from functools import lru_cache
from itertools import product
from inverse_output import jumps
from inverse_cubic import low_rows,read_signed


@lru_cache(None)
def reverse_jumps(B,upper):
    if B<0:return ()
    return tuple((low,e) for low in range(10) for top,e in jumps(B,low) if top==upper)


@lru_cache(None)
def high_roots(u,t,high):
    """high contains S_s,...,S_(s-u+1).  Return all R_t and R_u,...,R_1."""
    s=(t+u)//2
    assert t>u and 2*s==t+u
    B=[5*sum(high[j]*high[i-j] for j in range(i+1)) for i in range(u)]
    if min(B)<0:return ()
    result=[]
    def add(i,upper,r,top_digit):
        if i==u:
            result.append((r[t],tuple(r[1:u+1]),top_digit))
            return
        degree=2*s-i
        idx=u-i
        known=sum(r[j]*r[degree-j] for j in range(idx+1,t))
        for low,e in reverse_jumps(B[i],upper):
            a,rem=divmod(-8*e-known,2*r[t])
            if rem or a%2:continue
            r[idx]=a
            add(i+1,low,r,top_digit)
            r[idx]=0
    for h,a in ((2,4),(5,2),(8,8)):
        for low,e in reverse_jumps(B[0],h):
            raw=a
            while raw<=2*abs(e): # r_u is a nonzero even integer
                for rt in (raw,-raw):
                    ru,rem=divmod(-4*e,rt)
                    if not rem and ru%2==0:
                        r=[0]*(t+1)
                        r[t],r[u]=rt,ru
                        add(1,low,r,h)
                raw*=10
    return tuple(set(result))


def complete(s,t,high,s0,roots=None):
    u=2*s-t
    if roots is None:roots=high_roots(u,t,high)
    hits=[]
    for rt,small,top_digit in roots:
        for r0,low,a0 in low_rows(s0):
            r=[0]*(t+1)
            r[0],r[1:u+1],r[t]=r0,small,rt
            digits=low
            S=[s0]
            for i in range(1,2*s+1):
                coeff=sum(r[j]*r[i-j] for j in range(max(0,i-t),min(t,i)+1))
                if coeff%8:break
                B,digits=read_signed(-coeff//8,digits)
                if B%5:break
                if i<=s:
                    known=sum(S[j]*S[i-j] for j in range(1,i))
                    v,rem=divmod(B//5-known,2*s0+1)
                    if rem:break
                    if s-i<u and v!=high[s-i]:break
                    S.append(v)
                else:
                    seen=sum(S[j]*S[i-j] for j in range(i-s,s+1))
                    if seen!=B//5:break
            else:
                if digits!=top_digit:continue
                sg=1 if r[t]>0 else -1
                p=tuple((sg*a-(3 if j==0 else 0))//2 for j,a in enumerate(r))
                assert sum(p)%3==0
                hits.append(dict(S=S,P=p,units=a0,top=top_digit))
    return hits


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lower-degree',type=int,required=True)
    p.add_argument('--leading',type=int,default=30)
    p.add_argument('--high-interior',type=int,default=8)
    p.add_argument('--terminal',type=int,default=2000)
    a=p.parse_args()
    u=a.lower_degree
    assert u>=2
    low=[z for z in range(a.terminal+1) if low_rows(z)]
    hits=[]
    tries=0
    profiles=0
    survivors=0
    for leading in range(1,a.leading+1):
        for sg in (-1,1):
            for rest in product(range(-a.high_interior,a.high_interior+1),repeat=u-1):
                high=(sg*leading,)+rest
                for t in range(u+2,5*u+1,2):
                    s=(t+u)//2
                    # With t>=2u there are no lower-square contributions at degree>t.
                    base_t=t if t<2*u else 2*u+(u%2)
                    roots=high_roots(u,base_t,high)
                    profiles+=len(roots)
                    tries+=a.terminal+1
                    if roots:
                        survivors+=1
                        for z in low:hits.extend(complete(s,t,high,z,roots))
    print(json.dumps(dict(scope=vars(a),numerator_degrees=list(range(u+2,5*u+1,2)),
                          last_output_coefficients_unbounded_and_signed=True,
                          high_terminal_triples=tries,feasible_terminal=low,
                          viable_high_profiles=profiles,viable_high_coefficient_degrees=survivors,
                          hits=hits),indent=2))


if __name__=='__main__':
    main()
