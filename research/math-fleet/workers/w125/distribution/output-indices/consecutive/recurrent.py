"""Classify 52 consecutive triangular outputs and certify an infinite 51-term family."""
from fractions import Fraction
import json
from runs import digits_ok, prove_rejection, read, tri

WIDTH = 52
BASE = 42
STARTS = list(range(787, 793))


def finite_layers():
    # Zero difference digits leave every state unchanged, including in a padded suffix.
    q = 10**5
    legal = [digits_ok(n) for n in range(q)]
    rows = []
    length = 0
    for n in range(2*q + WIDTH-1):
        length = length+1 if legal[tri(n)%q] else 0
        if length >= WIDTH:
            rows.append(n+1-WIDTH)
    counts = {}
    templates = {}
    for t in range(5, BASE+2):
        counts[t] = len(rows)
        if t >= BASE:
            labels = set()
            for n in rows:
                a = Fraction(n,q).limit_denominator(20000)
                b = n-a*q
                assert 0 <= a <= 2 and abs(b) <= 844
                labels.add((a,b))
            assert len(labels) == len(rows)
            templates[t%2] = labels
        if t <= BASE:
            candidates = (r+2*h*q for r in rows for h in range(10))
            rows = [n for n in candidates if first_bad(n,10*q) is None]
            q *= 10
    return counts, templates


def first_bad(n, modulus):
    y = tri(n)
    for s in range(WIDTH):
        if not digits_ok(y%modulus):
            return s
        y += n+s+1
    return None


def prove_upper():
    counts, templates = finite_layers()
    kept = rejected = 0
    for t in [BASE, BASE+1]:
        q = 10**t
        labels = templates[t%2]
        assert sorted(b for a,b in labels if not a) == STARTS
        for a,b in labels:
            for h in range(10):
                c = a+2*h
                if (c/10,b) in templates[(t+1)%2]:
                    kept += 1
                    continue
                n = c*q+b
                assert n.denominator == 1
                failure = first_bad(int(n),10*q)
                assert failure is not None
                prove_rejection(c,b,failure,t)
                rejected += 1
    assert all(digits_ok(tri(j)) for j in range(787,844))
    assert not digits_ok(tri(786)) and not digits_ok(tri(844))
    return dict(width=WIDTH, initial_lift_counts=counts, templates={str(k):[[str(a),str(b)] for a,b in sorted(v)] for k,v in templates.items()}, retained_transitions=kept, symbolically_rejected_transitions=rejected, exact_starts=STARTS, unique_maximal_run=[787,843])


def base_index(x):
    return (1000*x*x+500*x)//3 - 11


def family_templates():
    k = 24
    x = 10**k
    records = []
    for s in range(51):
        y = tri(base_index(x)+s)
        blocks = []
        for _ in range(4):
            y, tail = divmod(y,x)
            word = str(tail).zfill(k)
            d = word[0]
            assert word[:-6] == d*(k-6)
            blocks.append((d,word[-6:]))
        blocks.reverse()
        # At X=10^k every block d^(k-6)S has integer value d*(X-10^6)/9+S.
        # Reconstruct the quartic coefficients, in ascending order, over Q.
        poly = [Fraction(y)]
        state = read(str(y))
        for d,tail in blocks:
            a = Fraction(int(d),9)
            poly = [Fraction(int(tail))-10**6*a,*poly]
            poly[1] += a
            state = read(d*(k-6),state)
            assert read(d*2,state) == state
            state = read(tail,state)
        j = [Fraction(s-11),Fraction(500,3),Fraction(1000,3)]
        target = [Fraction(0)] * 5
        for u,c in enumerate(j):
            target[u] += c/2
            for v,b in enumerate(j):
                target[u+v] += c*b/2
        assert poly == target and state
        assert all(digits_ok(tri(base_index(10**v)+s)) for v in range(4,k,2))
        records.append(dict(offset=s,head=str(y),blocks=blocks))
    return records


if __name__ == '__main__':
    obj = prove_upper()
    obj['family'] = family_templates()
    print(json.dumps(obj,indent=2))
