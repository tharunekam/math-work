"""Independent column enumeration and integer six-site matching checks."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, log
import json


def trace(x, total, b, L):
    carry = 0
    mass = 1
    bits = []
    sizes = []
    for _ in range(L):
        z, a = total%b, x%b
        lo = z+1-carry
        out = int(a >= lo)
        ways = b-lo if out else lo
        assert 1 <= ways <= b
        other = z+b*out-a-carry
        assert 0 <= other < b
        budget = a+other+b-1-z if out == 0 else b-1-a+b-1-other+z
        assert budget == b-1-int(out != carry)
        mass *= ways
        sizes.append(ways)
        bits.append(out)
        total //= b
        x //= b
        carry = out
    return tuple(bits), mass, tuple(sizes)


def exhaust(b, L):
    N = b**L
    information = Counter()
    words = 0
    one = Counter(trace(x,z,b,1)[2][0] for x in range(b) for z in range(b))
    for z in range(N):
        observed = Counter()
        predicted = {}
        for x in range(N):
            c, mass, info = trace(x,z,b,L)
            observed[c] += 1
            predicted[c] = mass
            information[info] += 1
        assert observed == predicted
        words += len(predicted)
    expected = {}
    for seq in product(one, repeat=L):
        weight = 1
        for k in seq:
            weight *= one[k]
        expected[seq] = weight
    assert expected == information
    entropy = sum(n*log(b/k) for k,n in one.items())/(b*b)
    return dict(base=b, digits=L, pairs=N*N, combinationsOfTotalAndWord=words,
                meanInformationNatural=round(entropy, 10), entropyInBase=round(entropy/log(b),10))


def field():
    # Multiplication by T modulo T^3+T+4 over F_47.
    p = 47
    u,v,w = 1,0,0
    sites = []
    for exponent in range(p**3-1):
        if v == 1 and w == 0:
            sites.append(exponent)
        u,v,w = -4*w%p,(u-w)%p,v
    assert (u,v,w) == (1,0,0) and len(sites) == p
    assert len({sum(t) for t in combinations_with_replacement(sites,3)}) == comb(p+2,3)
    return sites


def fibre_check():
    a = field()
    left, right = a[::2],a[1::2]
    X = {sum(t):t for t in combinations(left,3)}
    Y = {sum(t):t for t in combinations(right,3)}
    counts = Counter(x-y for x in X for y in Y)
    rich = [t for t,n in counts.most_common(40)]
    frames = [(2,19,1,0,0), (2,19,3,41,81),
              (3,12,1,7,11), (3,12,5,217,17)]
    examples = []
    accepted = 0
    for t in rich:
        candidates = []
        for x, trip in X.items():
            y = x-t
            if y not in Y:
                continue
            words = []
            for b,L,r,u,v in frames:
                N = b**L
                xx = (r*x+u)%N
                yy = (-r*y+v)%N
                zz = (r*t+u+v)%N
                assert gcd(r,N)==1 and (xx+yy)%N==zz
                word,ways,_ = trace(xx,zz,b,L)
                assert word[-1] == int(xx+yy>=N)
                words.append((word,ways))
            candidates.append((trip+Y[y],words))
        assert len(candidates) == counts[t]
        # At each exact t, check both published greedy deletion budgets.
        all_sites = Counter(i for sites,_ in candidates for i in sites)
        assert max(all_sites.values()) <= comb(max(len(left),len(right))-1,2)
        for j in range(len(frames)):
            hist = Counter(words[j][0] for _,words in candidates)
            assert all(hist[ws[j][0]]<=ws[j][1] for _,ws in candidates)
        seen = [set() for _ in frames]
        used = set()
        matched = []
        for sites,words in candidates:
            if used.intersection(sites) or any(words[j][0] in seen[j] for j in range(len(frames))):
                continue
            used.update(sites)
            for j in range(len(frames)):
                seen[j].add(words[j][0])
            matched.append(sites)
        accepted += len(matched)
        if not examples or len(matched)>examples[-1]['disjointWithAllFourWordsDifferent']:
            examples.append(dict(exactSignedTotal=t, records=len(candidates),
                                 disjointWithAllFourWordsDifferent=len(matched),siteTuples=matched))
    return dict(sites=len(a),triplesWithRepetition=comb(len(a)+2,3), leftTripleLabels=len(X),
                rightTripleLabels=len(Y),integerPairs=len(X)*len(Y),
                occupiedIntegerDifferences=len(counts), auditedRichDifferences=len(rich),
                disjointSelectionsSummedOverFibres=accepted, bestExample=examples[-1])

print(json.dumps(dict(digitLaws=[exhaust(b,L) for b,L in [(2,7),(3,5),(4,4),(5,3)]],
                      actualSignedSix=fibre_check()),indent=2))
