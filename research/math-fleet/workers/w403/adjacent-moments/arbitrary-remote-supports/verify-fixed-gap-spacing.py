from fractions import Fraction
from math import comb, factorial, gcd, lcm, isqrt
from hashlib import sha256
import json

def odd(n):
    return n // (n & -n)

def v2(n):
    return (n & -n).bit_length() - 1

def prefixes(d, precision, desired=None, input_marks=None):
    modulus = 1 << (precision + v2(d) + 1)
    slots = isqrt(2 * (precision + v2(d) + 2)) + 2
    values = [1] * (slots + 1)
    mask = []
    for e in range(1,precision+1):
        if input_marks is None:
            bit = ((desired - values[0]) >> (e + v2(d))) & 1
        else:
            bit = e in input_marks
        if bit:
            mask.append(e)
            for j in range(slots):
                values[j] = (values[j] + ((d+j) * values[j+1] << e)) % modulus
    return mask, values[0]

def reciprocal_word(es, p):
    return sum(1 << (p-e) for e in es)

def direct(d, es):
    out=0
    for tag in range(1<<len(es)):
        term=1
        count=0
        for i,e in enumerate(es):
            if (tag>>i)&1:
                term*= (d+count)*(1<<e)
                count+=1
        out+=term
    return out

def odd_den_bound(d, sigma):
    # u=z (1+u)^(ell/d). Exact Lagrange coefficients.
    ell=d-sigma-1
    L=1
    for j in range(1,d//sigma+1):
        a=Fraction(1,j)
        for k in range(j-1):
            a *= Fraction(j*ell-k*d,(k+1)*d)
        L=lcm(L,odd(a.denominator))
    return L

def verify(p=192, gap_max=256, multiple=10, difference_max=None):
    sanity=0
    for d in range(1,13):
        for p0 in range(1,9):
            es=[e for e in range(1,p0+1) if (e*d+2*e*e)%5<3]
            n=direct(d,es)
            m,s=prefixes(d,p0,n)
            assert m==es and (s-n)%(1 << (p0+v2(d)+1))==0
            sanity+=1
    tr=[]
    results={'unstableGaps':0,'stableGaps':0,'orientedDifferences':0,'noCoherentPhase':0,'universalBound':0,'prefixExcludes':0,'unresolved':0}
    for g in range(20,gap_max+1,2):
        F=odd(factorial(g-1)); V=v2(factorial(g-1))
        if (F-1)%(1<<(v2(g)+1)):
            results['unstableGaps']+=1
            continue
        results['stableGaps']+=1
        inv=pow(F,-1,1<<(p+v2(g)+1))
        E,_=prefixes(g,p,inv)
        for a,b in ((0,2),(2,0)):
            h0=V+(1 if a==2 else -1)
            sigma=g+a-b-1
            _,target=prefixes(b+1,p,input_marks=set(E))
            D,small=prefixes(a+1,p,target)
            assert (small-target)%(1<<(p+1))==0
            U=reciprocal_word(D,p)-reciprocal_word(E,p)
            dmax = multiple*sigma if difference_max is None else difference_max+a-b
            for d in range(sigma+3,dmax+1,2):
                results['orientedDifferences']+=1
                if h0%gcd(d,sigma):
                    kind='noCoherentPhase'
                else:
                    assert d%sigma
                    L=odd_den_bound(d,sigma)
                    if 2*L<=d:
                        kind='universalBound'
                    else:
                        # L*(1/2 + U/d) must be an integer. U is scaled by 2^p
                        # with error <=1. Test outward, including both endpoints.
                        den=d*(1<<p)
                        num=(L*den)//2+L*U
                        dist=min(num%den,(-num)%den)
                        kind='prefixExcludes' if dist>L else 'unresolved'
                results[kind]+=1
                tr.append(f'{g},{a},{d},{kind}\n')
    return {'gapInterval':[20,gap_max], **({'maximumDOverSigma':multiple} if difference_max is None else {'maximumStationaryCountDifference':difference_max}),'maskBits':p,
            'directSubsetLiftChecks':sanity, **results, 'rowSHA256':sha256(''.join(tr).encode()).hexdigest()}

if __name__=='__main__':
    import sys
    result = verify(1024,1022,difference_max=1024) if '--uniform' in sys.argv[1:] else verify()
    print(json.dumps(result,indent=2))
