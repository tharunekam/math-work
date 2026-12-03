"""Dyadic window duals using exact signed-digit counts and coverage moments."""
from collections import Counter
from functools import cache
from math import comb, isqrt


@cache
def volume(n,k):
    return sum(comb(n,i) for i in range(min(n,k)+1)) if k>=0 else 0


@cache
def mixed_frontier(positive, negative, cap):
    candidates=sorted((*((a+1,b) for a,b in positive if a<cap),
                       *((a,b+1) for a,b in negative if b<cap)))
    kept=[]
    least_negative=cap+1
    for a,b in candidates:
        if b<least_negative:
            kept.append((a,b))
            least_negative=b
    return tuple(kept)


@cache
def missing_differences(caps):
    """caps gives allowed sign sizes as digits v−1,...,0 are appended.

    The top digit 2^v is optionally available as a single plus digit. Count
    unrepresented *positive* differences below 2^v; zero is always present.
    Frontier states may grow with rank; this routine does not enumerate amounts.
    """
    current={(((0,0),),((1,0),)):1}
    for cap in caps:
        following=Counter()
        for (off,on),multiplicity in current.items():
            mixed=mixed_frontier(off,on,cap)
            if off or mixed:
                following[off,mixed]+=multiplicity
            if on or mixed:
                following[mixed,on]+=multiplicity
        current=following
    return (1<<len(caps))-sum(count for (off,on),count in current.items() if off)


@cache
def high_neighbors(n,m):
    """Multiplicity of two neighboring high-part residual digit allowances."""
    pairs=Counter({(-1,m):1})
    for copies_of_B in range(3):
        for trailing in range(n):
            for ones in range(min(n-trailing-1,m-copies_of_B)+1):
                a=max(-1,m-copies_of_B-ones-trailing)
                b=max(-1,m-copies_of_B-ones-1)
                if max(a,b)>=0:
                    pairs[a,b]+=comb(n-trailing-1,ones)
        a=max(-1,m-copies_of_B-n)
        b=m-copies_of_B-1 if copies_of_B<2 else -1
        if max(a,b)>=0:
            pairs[a,b]+=1
    return pairs


@cache
def prefix_moments(v,n,a,b):
    """Total increments, sum of exclusive prefixes, sum of their squares."""
    if n==0:
        return volume(v,b)-volume(v,a),0,0
    left,first_left,second_left=prefix_moments(v,n-1,a,b)
    right,first_right,second_right=prefix_moments(v,n-1,max(-1,a-1),max(-1,b-1))
    length=1<<(n-1)
    return (left+right,first_left+first_right+length*left,
            second_left+second_right+2*left*first_right+length*left*left)


@cache
def coverage_moments(s,h,v,w):
    """Upper weights for center bins of 2^v points, test windows of 2^w."""
    assert 0<v<s and 0<w<s
    if w<v:
        first=second=0
        for (a,b),count in high_neighbors(s-v,h-1).items():
            value=volume(w,max(a,b))
            first+=count*value
            second+=count*value*value
        return first,second
    extra=w-v
    number=1<<extra
    first=second=0
    for (a,b),count in high_neighbors(s-w,h-1).items():
        change,partial,squares=prefix_moments(v,extra,a,b)
        if b>a:
            partial+=change
            squares+=change*change
        base=volume(w,a)
        first+=count*(partial+number*base)
        second+=count*(squares+2*base*partial+number*base*base)
    return first,second


def certify(s,h,v,w,caps):
    assert len(caps)==v and min(caps)>=1 and max(caps)<h
    assert all(x<=y for x,y in zip(caps,caps[1:]))
    missing=missing_differences(tuple(caps))
    first,second=coverage_moments(s,h,v,w)
    upper=first+isqrt(4*missing*second)
    return missing,first,second,upper
