"""Exact finite-field table and dodecagon obstruction for ten regular host sites."""
from collections import Counter
from itertools import combinations
from verify_eleven_circular import check

CASES = [(10,61,8,9), (11,331,38,8), (12,73,7,10), (13,53,4,9),
         (14,113,2,7), (15,31,3,8), (16,97,19,5), (17,103,3,4)]

def exceptional():
    p, g = 73, 7
    def trace(k):
        return (pow(g, k % 24, p) + pow(g, (-k) % 24, p)) % p
    old = {(2-trace(2*i)) % p for i in range(1,7)}
    residues = []
    for j in [0,1]:
        for t in range(1,p):
            if j == 0 and t in [1,p-1]:
                continue
            squares = [(1+t*t-t*trace(2*i-j)) % p for i in range(12)]
            old_count = sum(x in old for x in squares)
            fresh = Counter(x for x in squares if x not in old)
            if old_count + sum(sorted(fresh.values(), reverse=True)[:2]) < 10:
                continue
            assert j == 1 and old_count == 6 and sorted(fresh.values()) == [2,2,2]
            assert len({x for x in squares if x in old}) == 3
            for x in fresh:
                a, b = [i for i in range(12) if squares[i] == x]
                assert (a+b-j) % 12 == 0
            residues.append(t)
    assert residues == [13,28,32,41,45,60]
    lengths = sorted({(x-y)**2 % p for x,y in combinations([0]+residues,2)})
    assert lengths == [2,6,8,16,19,23,54,69,70]
    print("edge-axis residues", residues, "seven-site squared differences", lengths)

if __name__ == "__main__":
    for n,p,g,expected in CASES:
        actual = check(n,p,g)
        assert actual == expected, (n,p,g,actual)
        print(n,p,g,actual)
    exceptional()
