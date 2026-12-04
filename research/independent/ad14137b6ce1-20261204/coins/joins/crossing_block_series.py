"""Exact lexicographic sign distributions using reset blocks and centered width."""
from collections import Counter
from math import gcd


class PrefixSums:
    def __init__(self, size):
        self.tree = [0] * (size + 1)
        self.total = 0

    def add(self, rank, value):
        self.total += value
        i = rank + 1
        while i < len(self.tree):
            self.tree[i] += value
            i += i & -i

    def before(self, end):
        value = 0
        while end:
            value += self.tree[end]
            end -= end & -end
        return value


def brute_distribution(a, d, L):
    def score(c):
        p, n = c
        return a*p + (d-a)*n, p-n

    layer = {((0, 0), (1, 0)): 1}
    result = []
    for l in range(L+1):
        dist = Counter()
        after = Counter()
        for (u,v),mass in layer.items():
            dist[u] += mass
            k = min((u[0]+1,u[1]), (v[0],v[1]+1), key=score)
            after[u,k] += mass
            after[k,v] += mass
        result.append(dist)
        layer = after
    return result


def target_slots(a, d, cells):
    b = d-a
    targets = {}
    for m,l in cells:
        slots = []
        for k in range(1,m//a+1 if d<=l+1 else 1):
            p,n = m+b*k-1,m-a*k
            base = d*p//b+d*n//a
            if base <= l:
                slots.append((p,n,l-base))
        targets[m,l] = slots
    return targets


def centered_table(a,d,requirements,L):
    """Return requested D[p,n,base+r]. All source arithmetic is unsigned."""
    assert 0<a<d and gcd(a,d)==1
    b = d-a
    if not requirements:
        return {}
    N = max(n for p,n,r in requirements)
    P = max(p for p,n,r in requirements)
    R = max(r for p,n,r in requirements)
    by_row = [-1]*(N+1)
    for p,n,r in requirements:
        by_row[n] = max(by_row[n],p)
    for n in range(N-1,-1,-1):
        by_row[n] = max(by_row[n],by_row[n+1])
    width = L + (P+N+3).bit_length() + 4
    radix = 1 << width
    field = radix-1
    masks = [(1 << (width*(r+1)))-1 for r in range(R+1)]
    prefixes = [mask//field for mask in masks]
    cols = [PrefixSums(a) for _ in range(P+1)]
    packed = {}
    for n,limit in enumerate(by_row):
        row = PrefixSums(b)
        nbase, rn = divmod(d*n,a)
        for p in range(limit+1):
            pbase,rp = divmod(d*p,b)
            room = min(R,L-pbase-nbase)
            if room < 0:
                break
            x0 = row.before(rp+1)
            y0 = cols[p].before(rn)
            left = row.total-x0 + cols[p].total-y0
            shifted = x0+y0
            # 1/(1-z) on the numerator only at (p,n)=(0,0).
            initial = prefixes[room] if p==0 and n==0 else 0
            val = (left + (shifted << width) + initial) & masks[room]
            offset=1
            while offset<=room:
                val = (val+(val << (offset*width))) & masks[room]
                offset*=2
            row.add(rp,val)
            cols[p].add(rn,val)
            if (p,n) in requirements.pairs:
                packed[p,n] = val
    return {(p,n,r):(packed[p,n] >> (r*width)) & field for p,n,r in requirements}


class Requirements(set):
    @property
    def pairs(self):
        if not hasattr(self, '_pairs'):
            self._pairs={(p,n) for p,n,r in self}
        return self._pairs


def crossing_counts(a,d,cells):
    cells = tuple(cells)
    slots = target_slots(a,d,cells)
    rq = Requirements(s for group in slots.values() for s in group)
    values = centered_table(a,d,rq,max(l for m,l in cells))
    return {cell:sum(values[s] for s in ss) for cell,ss in slots.items()}


def verify_complete_distributions(L,den):
    tested=0
    for d in range(2,den+1):
        for a in range(1,d):
            if gcd(a,d)!=1:
                continue
            direct=brute_distribution(a,d,L)
            b=d-a
            rq=Requirements()
            for p in range(L+1):
                for n in range(L+1):
                    base=d*p//b+d*n//a
                    rq.update((p,n,l-base) for l in range(base,L+1))
            values=centered_table(a,d,rq,L)
            for l in range(L+1):
                expected=Counter({(0,0):1})
                for p,n,r in rq:
                    if d*p//b+d*n//a+r==l:
                        mass=values[p,n,r] - int(p==0 and n==0)
                        if mass:
                            expected[p+1,n]=mass
                assert expected==direct[l],(a,d,l,expected-direct[l],direct[l]-expected)
                tested+=1
    return tested
