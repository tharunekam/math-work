"""Exact finite models for adversarial tests of proposed Sidon identities.

No search for optimal small rulers. Every generated model is verified directly
by its distinct positive differences. All arithmetic used by the extractors is
integral. These finite checks cannot establish an asymptotic theorem.
"""

from collections import Counter
from itertools import combinations
from math import comb


def factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def cyclic_trace_model(p):
    """Explicit trace-zero model in F_p[X]/(X^3+aX+b).

    This is a generator, not an assumed theorem: the cardinality and every
    nonzero directed cyclic difference are checked before the model is used.
    """
    for aa in range(p):
        for bb in range(p):
            if all((x**3 + aa*x + bb) % p for x in range(p)):
                a, b = aa, bb
                break
        else:
            continue
        break
    else:
        raise ValueError("no irreducible cubic found")

    def mul(x, y):
        c = [0] * 5
        for i in range(3):
            for j in range(3):
                c[i+j] += x[i] * y[j]
        for i in (4, 3):
            c[i-3] -= b * c[i]
            c[i-2] -= a * c[i]
        return tuple(z % p for z in c[:3])

    one = (1, 0, 0)

    def power(x, n):
        z = one
        while n:
            if n & 1:
                z = mul(z, x)
            x = mul(x, x)
            n //= 2
        return z

    order = p**3 - 1
    divisors = factors(order)
    for integer in range(1, p**3):
        candidate = (integer % p, (integer // p) % p, integer // p**2)
        if all(power(candidate, order // d) != one for d in divisors):
            generator = candidate
            break
    else:
        raise AssertionError("generator not found")

    traces = []
    for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        ep, ep2 = power(e, p), power(e, p*p)
        trace = tuple((e[i] + ep[i] + ep2[i]) % p for i in range(3))
        assert trace[1:] == (0, 0)
        traces.append(trace[0])

    period = p*p + p + 1
    x = one
    marks = []
    for i in range(period):
        if sum(x[j] * traces[j] for j in range(3)) % p == 0:
            marks.append(i)
        x = mul(x, generator)
    assert len(marks) == p + 1
    directed = Counter((x-y) % period for x in marks for y in marks if x != y)
    assert len(directed) == period - 1 and set(directed.values()) == {1}
    return period, tuple(marks)


class SidonModel:
    def __init__(self, marks):
        self.marks = tuple(sorted(set(marks)))
        assert len(self.marks) == len(marks)
        self.k = len(self.marks)
        self.diameter = self.marks[-1] - self.marks[0] if self.marks else 0
        self.edges = {}
        for i, j in combinations(range(self.k), 2):
            d = self.marks[j] - self.marks[i]
            if d in self.edges:
                raise ValueError(("repeated positive difference", d, self.edges[d], (i, j)))
            self.edges[d] = (i, j)
        self.triples = {}
        self.row = Counter()
        self.col = Counter()
        self.diagonal = Counter()
        for a, b, c in combinations(self.marks, 3):
            u, v = b-a, c-b
            assert (u, v) not in self.triples
            self.triples[u, v] = a
            self.row[u] += 1
            self.col[v] += 1
            self.diagonal[u+v] += 1

    def T(self, u, v):
        return int((u, v) in self.triples)

    def D(self, d):
        return int(d in self.edges)

    def window_factorial_moments(self, width):
        """Sum_x binomial(W_width(x),j), j=0,1,2,3, over support sites.

        W_width(x) counts marks in [x,x+width-1]. The zero-th moment
        uses all x from min(A)-width+1 through max(A), including empty windows.
        """
        assert width >= 1 and self.k >= 1
        direct = [0, 0, 0, 0]
        for x in range(self.marks[0] - width + 1, self.marks[-1] + 1):
            occupancy = sum(x <= a < x + width for a in self.marks)
            for degree in range(4):
                direct[degree] += comb(occupancy, degree)
        formula = [
            self.diameter + width,
            self.k * width,
            sum(max(width-d, 0) for d in self.edges),
            sum(max(width-u-v, 0) for u, v in self.triples),
        ]
        assert direct == formula, (self.marks, width, direct, formula)
        return formula

    def check_incidence(self):
        for d, (i, j) in self.edges.items():
            assert self.row[d] == self.k - j - 1
            assert self.col[d] == i
            assert self.diagonal[d] == j - i - 1
            assert self.row[d] + self.col[d] + self.diagonal[d] == self.k - 2
        assert len(self.triples) == comb(self.k, 3)


def constructed_models(primes=(3, 5, 7, 11, 13, 17, 19, 23, 29)):
    """Deterministic near-full models and boundary-changing variants.

    We use selected cyclic shifts, reflections, and interval truncations, not
    an exhaustive search or a finite extremal-value calculation.
    """
    for p in primes:
        period, original = cyclic_trace_model(p)
        shifts = sorted({0, 1, period//3, period//2, period-1, *original[:2]})
        for shift in shifts:
            shifted = tuple(sorted((a+shift) % period for a in original))
            for label, marks in [
                ("full", shifted),
                ("left_half", tuple(a for a in shifted if a <= period//2)),
                ("middle", tuple(a for a in shifted if period//5 <= a <= 4*period//5)),
                ("reflected", tuple(period-1-a for a in shifted)),
            ]:
                if len(marks) >= 3:
                    yield {"p": p, "period": period, "shift": shift, "variant": label}, SidonModel(marks)


if __name__ == "__main__":
    count = 0
    for metadata, model in constructed_models():
        model.check_incidence()
        for width in sorted({1, max(2, int(model.diameter**0.5)), max(2, model.diameter//3), model.diameter+1}):
            model.window_factorial_moments(width)
        count += 1
    print({"constructed_models_verified": count, "scope": "finite identity checks only; no asymptotic conclusion"})
