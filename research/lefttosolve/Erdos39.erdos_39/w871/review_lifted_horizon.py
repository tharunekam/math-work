"""Independent integer checks for the two-lift ruler. No project imports."""
from itertools import combinations
from math import isqrt
import json

p = 775000000000019
c = 376000000000000
old_width = 322000000000000


def quota(j):
    return isqrt(((1 << j) - 1) // (j + 2)**4) + 1


def first_ge(f, a, b, value):
    """First n in [a,b] with f(n)>=value, or b+1."""
    low, high = a, b + 1
    while low < high:
        mid = (low + high)//2
        if f(mid) >= value:
            high = mid
        else:
            low = mid + 1
    return low


def stationary(lo, hi, linear):
    # Count separately on the monotone half-lines, without taking quadratic roots.
    result = 0
    for sign, start, end in ((1, 0, hi), (-1, 1, -lo)):
        f = lambda t: 4*t*t+linear*sign*t
        for band in range(f(end)//(2*p)+1):
            cut = 2*p*band
            result += first_ge(f,start,end,cut+c) - first_ge(f,start,end,cut)
    return result


def check_small(p, c, old):
    mod = 2*p
    d0 = c-old
    rank_pairs = {}
    checks = 0
    all_costs = []
    Q = lambda i: (4*i*i+i)%mod
    for w in range(d0,c+1):
        bad_count = 0
        for u in range(mod):
            eligible = {i:(Q(i)-u)%mod for i in range(mod) if (Q(i)-u)%mod < w}
            assert len({i%p for i in eligible}) == len(eligible)
            for i,j in combinations(eligible,2):
                assert i<j and 0< c*(j-i)+eligible[j]-eligible[i]
                gap = c*(j-i)+eligible[j]-eligible[i]
                assert rank_pairs.setdefault(gap,(i%p,j%p)) == (i%p,j%p)
                checks += 1
            for i in eligible:
                j=(i+1)%mod
                if j in eligible and c+eligible[j]-eligible[i]<=old:
                    bad_count += 1
        assert bad_count == 2*sum(w-d for d in range(d0,w) if d%2)
        assert bad_count == 2*((w-d0)**2//4)
        all_costs.append(bad_count)
    return checks


def main():
    # Direct division independently verifies the supplied recursive order certificate.
    assert p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
    sizes=[quota(j) for j in range(124)]
    for j,k in enumerate(sizes):
        assert ((k-1)*(j+2)**2)**2 < 2**j <= (k*(j+2)**2)**2
    occupied=[]
    supplies=[]
    slope_lower=[]
    for j,center_index in ((72,4),(73,1),(74,2),(75,3)):
        center=(2*center_index*p+3)//8
        b=8*center+1-2*center_index*p
        if j<=73:
            lo=-(sizes[j]//2)
            hi=lo+sizes[j]-1
        else:
            lo,hi=(-40000000,10000000) if j==74 else (-90000000,10000000)
        hit=stationary(lo,hi,b)
        assert hit>=sizes[j] and c*(hi-lo)+c-1<2**j
        assert max(abs(8*lo+b+4),abs(8*hi+b+4))<2*p-c+1
        lower=c+8*lo+b+4
        slope_lower.append(lower)
        assert lower>old_width
        start,end=(center+lo)%p,(center+hi)%p
        occupied += [(start,end)] if start<=end else [(0,end),(start,p-1)]
        supplies.append(hit)
    lower,upper=1+occupied[0][1],1+occupied[0][1]
    first_full=0
    while c*(2*p-1)+c-1>=2**first_full:
        first_full+=1
    short_slack=[]
    for j in range(76,first_full):
        N=(2*p*(sizes[j]-1))//c+1
        assert N*c> 2*p*(sizes[j]-1)
        assert c*N-1<2**j
        short_slack.append(2**j-c*N)
        occupied.append((upper,upper+N-1))
        upper+=N
    assert all(hi<next_lo for (_,hi),(next_lo,_) in zip(sorted(occupied),sorted(occupied)[1:]))
    assert all(0<=lo<=hi<p for lo,hi in occupied)
    assert 8*(upper-1)+5<2*p-(c-1)
    d0=c-old_width
    v=p-sum(sizes[72:first_full])
    margins=[]
    for j in reversed(range(first_full,124)):
        w=min(c,2*v+d0)
        assert w<=p and w%2==d0%2==0
        # n terms with values 1,3,...,2n-1 per physical lift.
        n=(w-d0)//2
        guaranteed=(2*v*w-2*n*n+2*p-1)//(2*p)
        assert guaranteed>=sizes[j]
        margins.append((guaranteed-sizes[j],j,v,w,guaranteed))
        v-=sizes[j]
    trials=sum(check_small(prime,slope,old) for prime in (7,11,13,17,19,23,29,31)
               for slope in range(4,prime,2) for old in range(2,slope,2))
    return dict(prime_trial_division_through=isqrt(p),first_full=first_full,
                stationary_supplies=supplies,stationary_guaranteed_adjacent_gaps=slope_lower,
                first_short=lower,last_short_exclusive=upper,minimum_short_slack=min(short_slack),
                minimum_full_margin=min(margins),free_left=v,total=sum(sizes),
                final_size=sizes[-1],small_parameter_pair_checks=trials)


if __name__ == '__main__':
    print(json.dumps(main(),indent=2))
