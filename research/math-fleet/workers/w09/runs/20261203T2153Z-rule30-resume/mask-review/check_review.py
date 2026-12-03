"""Independent finite checks and exact certificate arithmetic for REVIEW.md."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path


def words(length):
    return product((0, 1), repeat=length)


def step(c, a, b):
    return c ^ (a | b)


def emit(c, a):
    return (1-c)*a


def direct_language(driver, initial):
    # Enumerate state histories, then retain distinct words and possible endpoints.
    masks = defaultdict(set)
    for states in words(len(driver) + 1):
        if states[0] not in initial:
            continue
        if any(states[t] and states[t+1] != 1-c for t, c in enumerate(driver)):
            continue
        e = tuple(emit(c, a) for c, a in zip(driver, states))
        masks[e].add(states[-1])
    return {e: frozenset(terminal) for e, terminal in masks.items()}


U, A, B = map(frozenset, [(0, 1), (0,), (1,)])
tables = [
    {U: {0: U, 1: B}, A: {0: U}, B: {1: B}},
    {U: {0: U}, A: {0: U}, B: {0: A}},
]


def subset_language(driver):
    masks = {(): U}
    for c in driver:
        masks = {e + (emission,): after
                 for e, before in masks.items()
                 for emission, after in tables[c][before].items()}
    return masks


def raw_count(c, state):
    u, a, b = state
    return (u+a, b, 0) if c else (u+a, 0, u+b)


def automaton():
    for c in (0, 1):
        for before in U, A, B:
            actual = defaultdict(set)
            for a, b in product(before, (0, 1)):
                actual[emit(c, a)].add(step(c, a, b))
            assert actual == tables[c][before]
    maxima = []
    for m in range(9):
        sizes = []
        for driver in words(m):
            direct = direct_language(driver, U)
            assert direct == subset_language(driver)
            counts = (1, 0, 0)
            for c in driver:
                counts = raw_count(c, counts)
            terminals = Counter(direct.values())
            assert counts == tuple(terminals[s] for s in (U, A, B))
            sizes.append(len(direct))
        maxima.append(max(sizes))
    assert maxima == [1, 2, 3, 4, 5, 7, 10, 13, 17]
    return maxima


def forced_center(west, mask):
    row = west
    center = [row[0]]
    for e in mask:
        next_center = row[1] ^ row[0] ^ e
        interior = [row[k+1] ^ (row[k] | row[k-1]) for k in range(1, len(row)-1)]
        row = (next_center, *interior)
        center.append(row[0])
    return tuple(center)


def triangle():
    count = 0
    for m in range(7):
        for e in words(m):
            centers = set()
            for west in words(m+1):
                c = forced_center(west, e)
                centers.add(c)
                for h in range(m+1):
                    assert c[:h+1] == forced_center(west[:h+1], e[:h])
                    flipped = (*west[:h], 1-west[h])
                    assert forced_center(flipped, e[:h])[-1] == 1-c[h]
                count += 1
            assert len(centers) == 2**(m+1)
    return count


def actual_small_seed():
    last_start, max_m = 127, 9
    rows = [{0}]
    for _ in range(last_start+max_m):
        old = rows[-1]
        rows.append({j for j in range(min(old)-1, max(old)+2)
                     if ((j-1 in old) ^ (j in old or j+1 in old))})
    checks = 0
    for m in range(max_m+1):
        fibers = defaultdict(dict)
        for s in range(last_start+1):
            west = tuple(int(-j in rows[s]) for j in range(m+1))
            c = tuple(int(0 in rows[s+j]) for j in range(m+1))
            e = tuple(int(0 not in rows[s+j] and 1 in rows[s+j]) for j in range(m))
            assert forced_center(west, e) == c
            assert e in subset_language(c[:-1])
            assert fibers[c].setdefault(e, west) == west
            checks += 1
        for mapping in fibers.values():
            assert len(set(mapping.values())) == len(mapping)
    return checks


def rational_bounds():
    r, w = Q(677,500), Q(37,50)
    slack = {k: [] for k in ('one U', 'one A', 'two U', 'two A', 'tail U', 'tail A')}
    for l in (1,2,3):
        slack['one U'].append(r**(l+1) - (1+l*w))
        slack['one A'].append(w*r**(l+1) - (1+(l-1)*w))
        slack['two U'].append(r**(l+2) - (l+1))
        slack['two A'].append(w*r**(l+2) - l)
    for l in range(4):
        slack['tail U'].append(2*r**l - (l+1))
        slack['tail A'].append(2*w*r**l - max(1,l))
    assert all(min(delta) > 0 for delta in slack.values())
    assert r > Q(4,3) and w < 1
    return {k: str(min(delta)) for k, delta in slack.items()}


# α solves α^8-3α^4-1=0. Rational interval bounds suffice for strict inequalities.
lo, hi = Q(1348,1000), Q(1349,1000)


def poly(x):
    return x**8 - 3*x**4 - 1


def lower(terms):
    # A Laurent polynomial as (coefficient, exponent) pairs.
    return sum(min(q * lo**p, q * hi**p) for q, p in terms)


def terms(*summands):
    """Combine Laurent terms, represented as (coefficient, exponent) pairs."""
    d = defaultdict(int)
    for part in summands:
        for q, e in part:
            d[e] += q
    return [(q, e) for e, q in d.items() if q]


def scale_list(q, part):
    return [(q*c, p) for c, p in part]


def identically_zero_at_root(part):
    if not part:
        return True
    low_degree = min(p for q,p in part)
    d = {p-low_degree: q for q,p in part}
    for p in range(max(d), 7, -1):
        a = d.pop(p, 0)
        d[p-4] = d.get(p-4, 0) + 3*a
        d[p-8] = d.get(p-8, 0) + a
    return not any(d.values())


def spectral():
    assert poly(lo)<0<poly(hi)
    def image(v, c):
        u,a,b = v
        numerator = (terms(u,a), b, []) if c=='1' else (terms(u,a), [], terms(u,b))
        return tuple([(q,p-1) for q,p in coord] for coord in numerator)
    def vertex(s):
        v = ([(1,0)],[(1,4),(-1,0)],[])
        for c in s:
            v = image(v, c)
        return v

    def one(s):
        return [(1,s)]
    # Images under normalized 0 and 1 maps, in order.
    target = {
        '': [one('0'),one('0')],
        '0': [one('00'),[(Q(1,2),'0'),(Q(1,2),'001')]],
        '00': [one('000'),one('001')],
        '000': [one('0000'),one('')],
        '0000': [one('0000'),one('00001')],
        '001': [[(Q(4,5),'0'),(Q(1,5),'00')],one('0')],
        '00001': [one('0'),one('0')],
    }
    strict = []
    equal = 0
    for s, pair in target.items():
        for c, mixture in zip('01',pair):
            assert sum(q for q,t in mixture) == 1
            assert all(q >= 0 and t in target for q,t in mixture)
            v = image(vertex(s),c)
            for j in range(3):
                parts = [scale_list(q,vertex(t)[j]) for q,t in mixture]
                diff = terms(*parts, scale_list(-1,v[j]))
                if identically_zero_at_root(diff):
                    equal += 1
                else:
                    bound = lower(diff)
                    assert bound > Q(1,100), (s,c,j,diff)
                    strict.append(bound)

    # The start after scaling by alpha cubed is dominated by vertex 0.
    assert identically_zero_at_root(terms(vertex('0')[0],[(-1,3)]))
    for s in target:
        diff = terms([(2,3)],scale_list(-1,terms(*vertex(s))))
        assert lower(diff) > 0

    # T_0001 applied to the proposed positive eigenvector equals itself.
    for x,y in zip(vertex('0001'),vertex('')):
        assert identically_zero_at_root(terms(x,scale_list(-1,y)))

    return equal,len(strict),min(strict)


if __name__ == '__main__':
    folder = Path(__file__).parent
    for name in ['MASK-LANGUAGE.md','MASKED-WITNESSES.md','mask_language.js','receipt.json']:
        print(name, sha256((folder/name).read_bytes()).hexdigest())
    print('Independent direct mask maxima:', automaton())
    print('Forced-triangle instances:', triangle())
    print('Actual-seed windows:', actual_small_seed())
    print('Minimum rational slack in each base family:', rational_bounds())
    print('Certified lower bound for smallest strict spectral margin:', spectral())
