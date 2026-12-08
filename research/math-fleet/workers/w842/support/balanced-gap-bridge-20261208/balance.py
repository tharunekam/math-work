"""Check a divisor-sieve residual file against exact balanced-support and affine certificates."""
import csv
import hashlib
import json
import sys
from collections import Counter
from functools import lru_cache
from math import comb, isqrt, lgamma, log


def triangular(n):
    return n * (n - 1) // 2


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(maxsize=131072)
def capacity(q, f, s, r):
    """Lower bound for the number of supports surviving both types of deletion."""
    slots = f*q
    if slots < r or 4*q < s:
        return -1
    block, extra = divmod(s, 4)
    # Floating point can skip a poor candidate. Every accepted one is checked with integers.
    def log_choose(n, k):
        return lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)
    if f*block >= r:
        estimate = log_choose(4*q,s) + (4-extra)*log_choose(f*block,r) - 3*log_choose(slots,r)
        if extra:
            estimate += extra*log_choose(f*(block+1),r)
        if estimate > log(slots)+1:
            return -1
    dense = choose(4*q,s) * choose(f*block,r)**(4-extra) * choose(f*(block+1),r)**extra
    dense_den = choose(slots,r)**3
    conflict = choose(slots,2) * (2*(f-1)*(slots-1) - (f-1)**2)**2
    conflict_den = (slots-1)**4
    lost = (conflict*dense_den + dense*conflict_den) // (conflict_den*dense_den)
    return max(-1, slots-lost)


def missing_group_safe(lo, hi, h):
    """Every target in the parity progression avoids all smaller triangular shifts."""
    for shift in range(2, h):
        n = (1+isqrt(8*(lo-shift)+1))//2
        while triangular(n)+shift <= hi:
            target = triangular(n)+shift
            if lo <= target and (target-lo)%2 == 0:
                return False
            n += 1
    return True



@lru_cache(maxsize=4096)
def weighted_capacity(q, f, s, r):
    """Exact weighted coefficient bound for dense r-tuples of balanced supports."""
    from fractions import Fraction
    from math import factorial
    M = q*f
    if 4*r < s or M < r or 4*q <= s or r <= 0:
        return -1
    # The integer proof accepts any 0 < u/v <= 1. This numerical search selects one.
    left, right = 0.000001, 4.0
    for _ in range(35):
        x = (left+right)/2
        mult = f*x*(1+x)**(f-1)/((1+x)**f-1)
        if mult < 4*r/s:
            left=x
        else:
            right=x
    x=(left+right)/2
    y=min(1, s/((4*q-s)*((1+x)**f-1)))
    ufrac=Fraction(y).limit_denominator(4096)
    u,v=ufrac.numerator,ufrac.denominator
    if u==0:return -1
    # A[j] = j! v^j [X^j](1+(u/v)((1+X)^f-1))^q.
    A=[1]
    coeff=[0]+[u*comb(f,k)*v**(k-1) for k in range(1,f+1)]
    for j in range(1,r+1):
        value=0
        falling=1
        for k in range(1,min(f,j)+1):
            value+=((q+1)*k-j)*coeff[k]*falling*A[j-k]
            falling*=j-k
        A.append(value)
    numerator=A[r]**4
    denominator=u**s * v**(4*r-s) * factorial(r)**4 * comb(M,r)**3
    pair=choose(M,2)*(2*(f-1)*(M-1)-(f-1)**2)**2
    pair_den=(M-1)**4
    return max(-1,M-(pair*denominator+numerator*pair_den)//(denominator*pair_den))



@lru_cache(maxsize=4096)
def mixed_capacity(q,s,r,extra=60):
    """Use six slots on q-extra labels and seven on extra labels."""
    from fractions import Fraction
    if q<extra or 4*r<s or 4*q<=s:
        return -1
    M=6*q+extra
    if M<r:return -1
    # Valid for every rational weight with 0<u<=v. The earlier 512m proof uses this one.
    weight=Fraction(15625*s,102024*(4*q-s))
    if weight>1:weight=Fraction(1,1)
    u,v=weight.numerator,weight.denominator
    def polynomial(f):
        return [1]+[u*comb(f,k)*v**(k-1) for k in range(1,f+1)]
    def convolution(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        return c
    def derivative(a):
        return [k*x for k,x in enumerate(a) if k]
    A,B=polynomial(6),polynomial(7)
    D=convolution(A,B)
    left=convolution(derivative(A),B)
    right=convolution(A,derivative(B))
    N=[(q-extra)*x+extra*y for x,y in zip(left,right)]
    # For H=A^(q-extra)B^extra, D*H'=N*H. B_j below is [X^j]H.
    coefficients=[1]
    for j in range(1,r+1):
        value=sum((N[k-1]-(j-k)*D[k])*coefficients[j-k]
                  for k in range(1,min(j,len(D)-1)+1))
        value,rem=divmod(value,j)
        if value<0 or rem:raise ValueError("invalid integer recurrence")
        coefficients.append(value)
    dense_num=coefficients[-1]**4
    dense_den=u**s * v**(4*r-s) * comb(M,r)**3
    pn=(q-extra)*6*5+extra*7*6
    pd=M*(M-1)
    conflict_num=comb(M,2)*(2*pn*pd-pn*pn)**2
    conflict_den=pd**4
    return M-(dense_num*conflict_den+conflict_num*dense_den)//(dense_den*conflict_den)


def balanced(lo, hi, gap, weighted=False, mixed=False):
    """Try one certificate on lo,lo+2,...,hi with the indicated fixed gap."""
    root = (1+isqrt(8*lo+1))//2
    order = isqrt(2*(lo+gap))
    for h in (2, 3, 4, 5):
        if not missing_group_safe(lo, hi, h):
            continue
        for s in range(root+3, root-1, -1):
            low_x, high_x = lo-h, hi-h
            if not triangular(s-2) < low_x <= high_x < triangular(s):
                continue
            if triangular(s-1) >= low_x and (triangular(s-1)-low_x)%2 == 0:
                continue
            r = (triangular(s)-high_x+1)//2
            for n in range(order-1,order+6):
                diff = triangular(n)+h-lo-gap
                if diff % 2 or diff < hi-lo:
                    continue
                e, q = diff//2, n//4
                if mixed:
                    if 6*q+60>=e and mixed_capacity(q,s,r)>=e:
                        return True
                    continue
                for copies in range(max(2,(e+q-1)//q),13):
                    if (weighted_capacity(q,copies,s,r) if weighted else capacity(q,copies,s,r)) >= e:
                        return True
    return False


def known_family(m):
    n = (1+isqrt(8*m+1))//2
    for order in (n,n+1):
        offset = m-triangular(order)
        if (order>=4 and 0<=offset<=3 or order>=5 and -2<=offset<=-1 or
                order>=33 and -8<=offset<=-3):
            return True
    return False


@lru_cache(maxsize=65536)
def previous_prime(limit):
    p = limit
    while p>=2 and any(p%k == 0 for k in range(2,isqrt(p)+1)):
        p -= 1
    return p


def affine_target(m, gap):
    """A single target may choose an L outside the row's common search interval."""
    for a in range(max(2,gap//m), min(2500,m*m//gap+2)+1):
        for h in (1,4):
            q = previous_prime((m-h-2)//(a+1))
            bottom, top = m-h-q-1, m-h-1
            if q<2 or a*q>=bottom:
                continue
            for L in range(bottom+(-gap-bottom)%a,top+1,a):
                b = (L+gap)//a
                if q < b <= q*q and max(a,b)<L:
                    if all(L%x for x in range((L+b-1)//b,a+1)):
                        return True
    return False


def random_target(m, gap):
    """Four outer roles and a uniformly saturated internal palette."""
    for delta in range(2,85):
        L = m-delta
        h = min(4,delta-1)
        r = delta-h
        product = L+gap
        for small in range(2,isqrt(product)+1):
            if product%small:
                continue
            for a,b in ((small,product//small),(product//small,small)):
                if max(a,b)>=L:
                    continue
                t = (L+a-1)//a
                if not 2<=t<=b or r >= 1<<min(t,7):
                    continue
                # In any factorization xy=L, either x or y is at most sqrt(L).
                if any(L%x==0 for x in range((L+b-1)//b,min(a,isqrt(L))+1)):
                    continue
                if any(L%y==0 for y in range(t,min(b,isqrt(L))+1)):
                    continue
                if r==1:
                    return True
                scale = 1<<20
                bound = scale*t
                for _ in range((t-1)//2):
                    bound = bound*r//(r-1)
                    if bound >= scale*6*b:
                        return True
    return False


def cover(lo, hi, gap, totals):
    if balanced(lo,hi,gap):
        totals["balanced_certificates"] += 1
    elif lo != hi:
        mid = lo + 2*((hi-lo)//4)
        cover(lo,mid,gap,totals)
        cover(mid+2,hi,gap,totals)
    elif known_family(lo):
        totals["known_family_pairs"] += 1
    elif affine_target(lo,gap):
        totals["single_affine_pairs"] += 1
    elif random_target(lo,gap):
        totals["single_random_pairs"] += 1
    elif balanced(lo,hi,gap,weighted=True):
        totals["weighted_pairs"] += 1
    elif balanced(lo,hi,gap,mixed=True):
        totals["mixed_pairs"] += 1
    else:
        raise ValueError(f"uncovered m={lo}, gap={gap}")


def main(path, top, bottom, width):
    counts = Counter()
    expected, pending, last_gap = top, None, set()
    digest = hashlib.sha256()
    with open(path,"rb") as binary:
        for line in binary:
            digest.update(line)
    with open(path) as fd:
        reader = csv.DictReader(fd)
        if reader.fieldnames != ["kind","lower","upper","value"]:
            raise ValueError("invalid scan header")
        for row in reader:
            lo,hi,value = map(int,(row["lower"],row["upper"],row["value"]))
            if hi!=expected or lo!=max(bottom,hi-hi//width):
                raise ValueError("noncontiguous target row")
            if row["kind"]=="row":
                if value<0: raise ValueError("invalid residual count")
                counts["rows"] += 1
                counts["crt_residual_checks"] += value
                expected, pending, last_gap = lo-1, None, set()
                continue
            if row["kind"]!="hole" or value%3 or not 99*lo<value<=511*hi or value in last_gap:
                raise ValueError("invalid residual gap")
            last_gap.add(value)
            pending=True
            counts["interval_gaps"] += 1
            # Other pairs already satisfy the near-ratio or far-ratio theorem.
            lo,hi = max(lo,value//511+1),min(hi,(value-1)//99)
            if lo>hi: continue
            counts["individual_pairs"] += hi-lo+1
            for first in (lo,lo+1):
                if first <= hi:
                    cover(first,hi-(hi-first)%2,value,counts)
    if expected!=bottom-1 or pending is not None:
        raise ValueError("incomplete scan")
    print(json.dumps(dict(upper=top,lower=bottom,width=width,scan_sha256=digest.hexdigest(),
                          **counts),sort_keys=True))


if __name__=="__main__":
    main(sys.argv[1],*map(int,sys.argv[2:]))

