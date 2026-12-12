import itertools, json, platform
from fractions import Fraction

# Exhaustive two-phase 3-by-2 bipartite graphs; all five partitions of 3 cores.
# Graphs are abstract, not geometric realizations. Test cover bound and averaging.
partitions = [((0,1,2),), ((0,),(1,2)), ((1,),(0,2)), ((2,),(0,1)), ((0,),(1,),(2,))]

def calc(mask):
    edges = {(i,j) for i in range(3) for j in range(2) if mask & (1 << (2*i+j))}
    nu = max((len(m) for s in range(3) for m in itertools.combinations(edges,s)
              if len({i for i,j in m}) == len(m) == len({j for i,j in m})), default=0)
    independent = max(sum(1 for i in range(5) if bits & (1<<i)) for bits in range(32)
                      if all(not(bits & (1<<i) and bits & (1<<(j+3))) for i,j in edges))
    assert independent == 5-nu
    rows = []
    for partition in partitions:
        row = [(len({i for i,j in edges if i in cluster}),
                len({j for i,j in edges if i in cluster})) for cluster in partition]
        assert nu <= sum(min(a,b) for a,b in row)
        rows.append(row)
    return nu, rows

values = [calc(mask) for mask in range(64)]
count = improvements = 0
for n0, rows0 in values:
    for n1, rows1 in values:
        for row0,row1 in zip(rows0,rows1):
            bound = sum(min(Fraction(a+c,2),Fraction(b+d,2)) for (a,b),(c,d) in zip(row0,row1))
            assert Fraction(n0+n1,2) <= bound
            assert min(n0,n1) <= bound
            old = sum(Fraction(a+c,2) for (a,b),(c,d) in zip(row0,row1))
            assert bound <= old
            improvements += bound < old
            count += 1
# Exact squared inequalities for the asymptotic example's limiting constants.
assert Fraction(1,4) + 1/Fraction('1.14')**2 > 1
assert (Fraction('.21')*Fraction('1.14'))**2*Fraction('.51') > Fraction('.14')**2
assert Fraction('.57')*Fraction('.21')*Fraction('1.01') < Fraction('.14')
print(json.dumps({'python':platform.python_version(),'graphs':64,'phase_pair_partition_checks':count,'strict_improvements':improvements,'asymptotic_scalar_checks':3,'discrepancies':0}, indent=2))
