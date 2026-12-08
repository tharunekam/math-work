"""Congruence sieve on the odd-multiple family of Dujella, Kazalicki and Petričević."""
import argparse,gzip,json
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
from padic_pencil import STRONG_SEXTUPLE

def sqrtq(q):
    x=F(isqrt(q.numerator),isqrt(q.denominator));assert x*x==q;return x

def modq(q,p):
    return q.numerator*pow(q.denominator,-1,p)%p

def one_prime(triple,p,whole_curve=False):
    a,b,c=triple
    s=sqrtq((1+a*b)*(1+a*c)*(1+b*c));z=a*b*c
    if any(v.numerator*v.denominator%p==0 for v in (a,b,c,a-b,b-c,c-a,s)):return
    a,b,c,s,z=[modq(x,p) for x in (a,b,c,s,z)]
    ab,ac,bc=a*b%p,a*c%p,b*c%p
    u,v=(ab+ac+bc)%p,(ab*ac+ac*bc+bc*ab)%p
    def plus(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;w,h=Q
        if x==w and (y+h)%p==0:return None
        if x==w:assert y==h;d=(3*x*x+2*u*x+v)*pow(2*y,-1,p)%p
        else:d=(h-y)*pow(w-x,-1,p)%p
        t=(d*d-u-x-w)%p
        return t,(d*(x-t)-y)%p
    def on(P):
        return P is None or (P[1]**2-(P[0]+ab)*(P[0]+ac)*(P[0]+bc))%p==0
    P,S=(0,z),(1,s);assert on(P) and on(S) and plus(S,plus(S,S)) is None
    step=plus(P,P);invz=pow(z,-1,p)
    squares={i*i%p for i in range(p)}
    directions=[(m,1) for m in range(p)]+[(1,0)]
    def permitted(xs,first,second):
        # A mark reducing to infinity adds only zero cleared forms.
        nums=[(first+x*second)%p for x in xs if x is not None]
        return all(first*u%p in squares for u in nums) and all(x*y%p in squares for x,y in combinations(nums,2))
    dirs=[(m,n) for m,n in directions if permitted([a,b],m,-n) and permitted([a,b],n,m)]
    Q=P;cases=[]
    splits=list(combinations(range(4),2))
    def mask_at(Q):
        assert on(Q)
        ext=[c]+[None if R is None else R[0]*invz%p for R in (Q,plus(Q,S),plus(Q,(1,-s%p)))]
        mask=0
        for k,inds in enumerate(splits):
            left=[a,b,*[ext[i] for i in inds]];right=[a,b,*[ext[i] for i in range(4) if i not in inds]]
            if any(permitted(left,m,-n) and permitted(right,n,m) for m,n in dirs):mask|=1<<k
        return mask
    if whole_curve:
        points=[None]+[(x,y) for x in range(p) for y in range(p) if on((x,y))]
        coset={plus(P,plus(R,R)) for R in points}
        odd={Q for Q in coset if mask_at(Q)}
        return dict(prime=p,curve_size=len(points),coset_size=len(coset),surviving_coset=sorted(odd,key=str),
                    surviving_curve=[Q for Q in points if mask_at(Q)],
                    coset_cases=[dict(Q=R,mask=mask_at(R)) for R in sorted(coset,key=str)])
    while True:
        cases.append(mask_at(Q));Q=plus(Q,step)
        if Q==P:break
        assert len(cases)<=p+3+2*isqrt(p)
    return {'prime':p,'period':len(cases),'base_poles':len(dirs),'masks':cases}

def main():
    par=argparse.ArgumentParser(description=__doc__)
    par.add_argument('--prime-bound',type=int,required=True)
    par.add_argument('--range',type=int,required=True)
    par.add_argument('--out',type=Path,required=True);a=par.parse_args()
    primes=[p for p in range(3,a.prime_bound+1,2) if all(p%d for d in range(2,isqrt(p)+1))]
    family=[]
    for triple in [STRONG_SEXTUPLE[:3],tuple(map(F,["30464/2223","4807/31824","10881/1292"])),
                   tuple(map(F,["-22815/5168","4807/31824","-8092/2223"]))]:
        rows=[r for p in primes if (r:=one_prime(triple,p)) is not None]
        masks=bytearray([63])*(a.range+1)
        for r in rows:
            rr=r['masks']
            line=(bytes(rr)*(len(masks)//len(rr)+1))[:len(masks)]
            for i,x in enumerate(line):masks[i]&=x
        surv=[(i,m) for i,m in enumerate(masks) if m]
        family.append({'triple':list(map(str,triple)),'prime_data':rows,'checked_interval':[0,a.range],
                       'surviving_n':surv,'surviving_pairs':sum(m.bit_count() for i,m in surv)})
        print('primes',len(rows),'positions',len(surv),'assignments',family[-1]['surviving_pairs'],'first',surv[:8])
    raw=json.dumps(family,separators=(',',':')).encode()+b'\n';a.out.write_bytes(gzip.compress(raw,mtime=0))

if __name__=='__main__':main()
