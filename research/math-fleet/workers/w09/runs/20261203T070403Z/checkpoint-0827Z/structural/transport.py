"""Exact majorization-transport audit for the rounded H2 polynomial.

This is a finite exploration tool, not a Lean proof and not a proof of H2.
Both measures have total mass one on exponent partitions of degree 2*n-2.
The left measure is the multinomial power (sum A/n)^(2*n-2).
The right measure is the exact rounding polynomial of upstream PR110491.

Transport is allowed from left partition lambda to right partition mu only
when lambda majorizes mu. A feasible transport is a Muirhead certificate.
All masses and the maximum-flow calculation use exact integers.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import comb, factorial, lcm
import argparse
import json
import time


def partitions(total, maximum=None, length=None):
    if total == 0:
        yield ()
        return
    if length == 0:
        return
    maximum = min(total, total if maximum is None else maximum)
    for a in range(maximum, 0, -1):
        for tail in partitions(total-a, a, None if length is None else length-1):
            yield (a,) + tail


def left_measure(n):
    m = 2*n-2
    numer = factorial(m)*factorial(n)
    den = n**m
    result = {}
    for short in partitions(m, length=n):
        shape = short + (0,)*(n-len(short))
        factor = 1
        for k in shape:
            factor *= factorial(k)
        for k in Counter(shape).values():
            factor *= factorial(k)
        result[shape] = Fraction(numer, den*factor)
    assert sum(result.values()) == 1
    return result


def right_measure(n):
    result = defaultdict(Fraction)
    for s in range(n):
        q, r = divmod(2*(n-1-s), n)
        extra = 2 if s == 0 else 1  # empty and full subset coincide
        subset_mass = Fraction(extra*comb(n, s), 2**n)
        for j in range(max(0, r+s-n), min(s, r)+1):
            shape = ((q+3,)*j + (q+2,)*(s-j) +
                     (q+1,)*(r-j) + (q,)*(n-s-r+j))
            assert len(shape) == n and sum(shape) == 2*n-2
            mass = subset_mass * Fraction(comb(s,j)*comb(n-s,r-j), comb(n,r))
            result[shape] += mass
    assert sum(result.values()) == 1
    return dict(result)


def direct_rounded_measure(n):
    """Round the entire original two-level exponent partition by majorization.

    Original lambda_s/n has high part q+2+r/n on s indices and low
    part q+r/n on the others. Put h=ceil(s*r/n) extra units on the
    high indices and r-h on the low indices. Prefix sums verify that
    the resulting integer partition majorizes lambda_s/n.
    """
    result = defaultdict(Fraction)
    for s in range(n):
        q,r=divmod(2*(n-1-s),n)
        h=(s*r+n-1)//n
        assert 0<=h<=s and 0<=r-h<=n-s
        shape=((q+3,)*h+(q+2,)*(s-h)+(q+1,)*(r-h)+(q,)*(n-s-r+h))
        original=((2*(n-1-s)+2*n,)*s+(2*(n-1-s),)*(n-s))
        assert dominates(tuple(n*k for k in shape),original)
        result[shape] += Fraction((2 if s==0 else 1)*comb(n,s),2**n)
    assert sum(result.values())==1
    return dict(result)


def original_measure(n):
    """Original RHS exponent partitions, before rounding, in x variables."""
    result=defaultdict(Fraction)
    for s in range(n):
        b=2*(n-1-s)
        shape=(b+2*n,)*s+(b,)*(n-s)
        result[shape]+=Fraction((2 if s==0 else 1)*comb(n,s),2**n)
    assert sum(result.values())==1
    return dict(result)


def dominates(left, right):
    s = 0
    for a,b in zip(left,right):
        s += a-b
        if s < 0:
            return False
    return s == 0


class Dinic:
    def __init__(self, n):
        self.g = [[] for _ in range(n)]

    def add(self, a, b, c):
        self.g[a].append([b,c,len(self.g[b])])
        self.g[b].append([a,0,len(self.g[a])-1])

    def flow(self, source, sink, limit):
        total = 0
        while total < limit:
            levels = [-1]*len(self.g)
            levels[source] = 0
            queue = deque([source])
            while queue:
                a = queue.popleft()
                for b,c,_ in self.g[a]:
                    if c and levels[b] == -1:
                        levels[b] = levels[a]+1
                        queue.append(b)
            if levels[sink] < 0:
                break
            nxt = [0]*len(self.g)

            def dfs(a, f):
                if a == sink:
                    return f
                while nxt[a] < len(self.g[a]):
                    e = self.g[a][nxt[a]]
                    b,c,rev = e
                    if c and levels[b] == levels[a]+1:
                        amount = dfs(b, min(c,f))
                        if amount:
                            e[1] -= amount
                            self.g[b][rev][1] += amount
                            return amount
                    nxt[a] += 1
                return 0

            while total < limit:
                amount = dfs(source,limit-total)
                if not amount:
                    break
                total += amount
        return total

    def reachable(self, source):
        seen = {source}
        queue = deque([source])
        while queue:
            a = queue.popleft()
            for b,c,_ in self.g[a]:
                if c and b not in seen:
                    seen.add(b)
                    queue.append(b)
        return seen


def audit(n, direct=False, original=False):
    start = time.monotonic()
    left = left_measure(n)
    if original:
        left={tuple(n*a for a in shape):mass for shape,mass in left.items()}
        right=original_measure(n)
    else:
        right = direct_rounded_measure(n) if direct else right_measure(n)
    # Shapes with the same admissible right neighbors can be merged exactly.
    rshapes = sorted(right,reverse=True)
    supply = defaultdict(Fraction)
    for shape, mass in left.items():
        mask = 0
        for i, rshape in enumerate(rshapes):
            if dominates(shape,rshape):
                mask |= 1 << i
        supply[mask] += mass
    denominator = 1
    for mass in list(supply.values())+list(right.values()):
        denominator = lcm(denominator,mass.denominator)
    masks = list(supply)
    nr, ns = len(right),len(supply)
    # Source -> RHS requirements -> allowed LHS supply -> sink.
    # This orientation makes a min-cut directly expose a Hall obstruction.
    source, sink = nr+ns,nr+ns+1
    network = Dinic(sink+1)
    for i, shape in enumerate(rshapes):
        network.add(source,i,int(right[shape]*denominator))
    for j,mask in enumerate(masks):
        network.add(nr+j,sink,int(supply[mask]*denominator))
        for i in range(nr):
            if mask >> i & 1:
                network.add(i,nr+j,denominator)
    flow = network.flow(source,sink,denominator)
    reached = network.reachable(source)
    missing = Fraction(denominator-flow,denominator)
    result = {
        'n':n,'mode':'original' if original else 'direct' if direct else 'H2','lhs_shapes':len(left),'rhs_shapes':nr,'supply_signatures':ns,
        'feasible':flow==denominator,'exact_deficit':str(missing),
        'float_deficit':float(missing),'seconds':round(time.monotonic()-start,3),
    }
    if missing:
        cut_shapes=[shape for i,shape in enumerate(rshapes) if i in reached]
        demand=sum(right[shape] for shape in cut_shapes)
        available=sum(mass for mask,mass in supply.items()
                      if any(mask>>i & 1 for i in reached if i<nr))
        assert demand-available == missing
        result['obstruction_shapes']=cut_shapes
        result['obstruction_demand']=str(demand)
        result['obstruction_supply']=str(available)
    balanced=(2,)*(n-2)+(1,)*2
    if original:
        balanced=tuple(n*a for a in balanced)
    result['balanced_lhs']=str(left[balanced])
    result['balanced_rhs']=str(right.get(balanced,0))
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,nargs='+')
    p.add_argument('--direct',action='store_true')
    p.add_argument('--original',action='store_true')
    p.add_argument('--compact',action='store_true')
    args=p.parse_args()
    for n in args.n:
        result=audit(n,args.direct,args.original)
        if args.compact:
            result.pop('obstruction_shapes',None)
        print(json.dumps(result),flush=True)
