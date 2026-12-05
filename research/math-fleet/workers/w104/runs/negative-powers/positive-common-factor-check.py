"""Upper-bound the generic common factor using special fibres over binary fields."""
from collections import Counter
from math import gcd


def bgcd(a,b):
    while b:
        if a.bit_length()<b.bit_length():a,b=b,a
        a^= b << (a.bit_length()-b.bit_length())
    return a


def trace_poly(i):
    return sum(1<<(1<<k) for k in range(i))


def extension_table(degree, modulus):
    q=1<<degree
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            x<<=1
            if x&q:x^=modulus
            y>>=1
        return z
    mult=[[mul(x,y) for y in range(q)] for x in range(q)]
    inverse=[0]+[next(y for y in range(1,q) if mult[x][y]==1) for x in range(1,q)]
    return mult,inverse


def specialize(a,va,b,vb,degree,mult,inverse):
    def pol(v,c):
        return [((v if j==0 else 0)^(c>>j&1)) for j in range(degree)]
    def lead(p):
        k=max(v.bit_length() for v in p)-1
        return (k,sum(((v>>k)&1)<<j for j,v in enumerate(p))) if k>=0 else (-1,0)
    u,v=pol(a,va),pol(b,vb)
    while True:
        dv,lv=lead(v)
        if dv<0:return lead(u)[0]
        nv={}
        while True:
            du,lu=lead(u)
            if du<dv:break
            e=du-dv
            factor=mult[lu][inverse[lv]]
            if factor not in nv:
                row=[0]*degree
                for j,pj in enumerate(v):
                    coeff=mult[factor][1<<j]
                    for k in range(degree):
                        if coeff>>k&1:row[k]^=pj
                nv[factor]=row
            row=nv[factor]
            u=[x^(y<<e) for x,y in zip(u,row)]
        u,v=v,u


def main(limit=2047):
    vals=[0,1]
    for _ in range(2,limit+1):
        vals.append(vals[-1]^(vals[-2]<<1))
    allpairs=risk=zero_only=gold=0
    distribution=Counter();unresolved=[];extra=0
    samples=[]
    for degree,modulus,trial in [(2,7,2),(3,11,2),(4,19,2),(4,19,6),(5,37,2),(6,67,2),(7,131,2),(8,283,2)]:
        mult,inv=extension_table(degree,modulus)
        ev=[0,1]
        for _ in range(2,limit+1):ev.append(ev[-1]^mult[trial][ev[-2]])
        samples.append((degree,mult,inv,ev))
    for a in range(3,limit,2):
        for b in range(a+4,limit+1,2):
            if gcd(a,b)!=1:continue
            allpairs+=1
            h=(b-a)//2
            possible=gcd((a-1)//2,(b-1)//2)
            if possible == h:
                risk+=1
                # The specialized gcd includes the full inner fibre W(x)=W(0).
                # Monicity as polynomials in x preserves the generic degree bound.
                upper=bgcd(vals[a]^1, vals[b]^1).bit_length()-1
                upper=min(upper,bgcd(vals[a]^(vals[a].bit_count()%2),vals[b]^(vals[b].bit_count()%2)).bit_length()-1)
                if upper>=h:
                    extra+=1
                    for degree,mult,inv,ev in samples:
                        upper=min(upper,specialize(vals[a],ev[a],vals[b],ev[b],degree,mult,inv))
                        if upper<h:break
                if upper>=h:unresolved.append((a,b,h,upper))
                distribution[upper]+=1
                zero_only+=upper==1
            if (a-1)&(a-2)==0 and (b-1)&(b-2)==0:
                i=(a-1).bit_length()-1;j=(b-1).bit_length()-1
                f=1 << (gcd(i,j)-1)
                assert vals[a]^1 == trace_poly(i)
                assert vals[b]^1 == trace_poly(j)
                # Common degree is exact for additive polynomials: all fibres are
                # translates of the intersection of the two kernels.
                assert bgcd(vals[a]^1,vals[b]^1).bit_length()-1 == f
                assert h//f >= 2
                gold += 1
    print(f'{allpairs} coprime pairs with h≥2 up to b={limit}. '
          f'Degree divisibility left {risk} possible H=1 pairs; special-fibre gcd left {len(unresolved)} unresolved '
          f'({zero_only} had a degree-one gcd in at least one specialization).')
    print(f'{extra} pairs needed extension-field specialization; unresolved examples', unresolved[:15])
    assert sum(distribution.values()) == risk
    print(f'{gold} pairs of Gold indices checked with known exact common translation degree.')
if __name__=='__main__':
    main()
