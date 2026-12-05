"""Exact uniform-activity scores on explicitly specified triangle-free graphs."""
from fractions import Fraction as Q
from itertools import combinations
from verify_hard_core import bits, configuration_data


def graph(labels, edge):
    return [sum(1 << j for j, b in enumerate(labels) if i != j and edge(a, b))
            for i, a in enumerate(labels)]


def scores(G):
    rows = configuration_data(G)
    prob = Q(1, len(rows))
    def E(f):
        return prob*sum(f(*row) for row in rows.values())
    a = max(k for k, *_ in rows.values())
    m = E(lambda k, r, e, w, R: k)
    v = E(lambda k, r, e, w, R: (k-m)**2)
    mr = E(lambda k, r, e, w, R: r)
    ee = E(lambda k, r, e, w, R: e)
    slope = (v-m)/v
    H = E(lambda k, r, e, w, R: (r-mr-slope*(k-m))**2)
    q = E(lambda k, r, e, w, R: (k-m)*(e-ee))
    s = E(lambda k, r, e, w, R: (e-ee)**2)-q*q/v
    flow = E(lambda k, r, e, w, R: sum((G[u] & R).bit_count()**2 for u in bits(R)))
    lower = (flow + m*q/v)**2/s if s else Q(0)
    return a, len(rows), a/m, v/m, H/(2*ee), lower/H if H else Q(0)


if __name__ == "__main__":
    examples = [
        ('C5', graph(range(5), lambda a,b: (a-b) % 5 in (1,4))),
        ('Petersen', graph(list(combinations(range(5), 2)), lambda a,b: set(a).isdisjoint(b))),
        ('Circulant(13; ±1, ±5)', graph(range(13), lambda a,b: (a-b) % 13 in (1,5,8,12))),
        ('Folded five-cube', graph(range(16), lambda a,b: (a^b).bit_count() in (1,4))),
    ]
    for name, G in examples:
        assert all(not (G[u] & G[v]) for u,v in combinations(range(len(G)),2) if G[u]>>v & 1)
        a,z,ratio,response,correction,captured = scores(G)
        print(name, a, z, *(str(round(float(x),6)) for x in (ratio,response,correction,captured)),
              sep=" | ")
