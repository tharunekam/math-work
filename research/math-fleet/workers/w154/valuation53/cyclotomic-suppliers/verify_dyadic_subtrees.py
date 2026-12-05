"""Check the subtree identities on the known examples and exhaust small binary weights."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod
from verify_prime_power_roots import factor

KNOWN = (6,60,90,87360,146361946186458562560000)


def check_binary_weights():
    limit = 10
    scale = 1 << limit
    tests = near = 0
    for count in range(1, limit+1):
        for exponents in combinations_with_replacement(range(1, limit+1),count):
            total = sum(scale >> h for h in exponents)
            if total >= scale:
                continue
            # A carry-based check independent of the inequalities below.
            reduced = [h for h in range(1,limit+1) if total & (scale>>h)]
            assert len(reduced)<=count
            for k in range(1,limit+1):
                assert sum(h>=k for h in exponents) >= sum(h>=k for h in reduced)
            tests += 1
            for length in range(1,limit+1):
                if total <= scale - (2*scale >> length):
                    continue
                near += 1
                assert all(sum(h>=k for h in exponents)>=length-k+1 for k in range(1,length+1))
                assert sum(exponents)>=length*(length+1)//2
    return tests,near


def free_part(n, factors, length, q):
    x = 2**length
    c = (x**q+1)//(x+1)
    roots = set(factor(c))
    seen = set()
    k_values = {}
    def visit(p):
        if p in seen or factors.get(p)!=1:
            raise ValueError("charged part")
        seen.add(p)
        children = factor(p+1)
        own = children.pop(2)
        if any(e!=1 for e in children.values()):
            raise ValueError("charged part")
        tree = {p}
        for child in children:
            tree.update(visit(child))
        k = own + sum(k_values[child] for child in children)
        k_values[p] = k
        weight = prod(Fraction(v+1,v) for v in tree)
        assert p*weight == 2**k
        assert Fraction(1,p+1) == prod((Fraction(v+1,v) for v in tree-{p}),start=Fraction(1))/2**k
        return tree
    try:
        for root in roots:
            visit(root)
    except ValueError:
        return False
    w = prod(Fraction(p+1,p) for p in seen)
    assert w == Fraction(x**q+x**(q-1),x**q+1)
    heights = [v-length for v in k_values.values()]
    u = sum(Fraction(1,2**h) for h in heights)
    assert 1-Fraction(2,x)<u<1
    assert max(roots)>=x*x-x+1
    for k in range(1,length+1):
        assert sum(p>=2**k*(x-1)+1 for p in seen)>=length-k+1
    if length>=2:
        assert n>2**(factors[2]+length*length+length*(length+1)//2-1)
    return True


if __name__ == "__main__":
    tests,near = check_binary_weights()
    checked = []
    for n in KNOWN:
        factors = factor(n)
        assert prod(1+p**e for p,e in factors.items())==2*n
        a = factors[2]
        binary_part = a & -a
        for q,jmax in factor(a//binary_part).items():
            for j in range(1,jmax+1):
                length = binary_part*q**(j-1)
                if free_part(n,factors,length,q):
                    checked.append((n,q,j,length))
    print(f"{tests} binary multisets strictly below one; {near} strict lower-bound cases.")
    print("Exact free parts among the five examples:",checked)
