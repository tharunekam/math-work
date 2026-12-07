"""Integer Farkas replay for two complete exclusions of three active diagonals."""
import itertools
import json
from collections import Counter
from pathlib import Path


def physical_rows(order, finite):
    dim = 8 if finite else 7
    zero = (0,)*dim
    def vec(j, a=1):
        q = list(zero)
        q[j] = a
        return tuple(q)
    def add(*v):
        return tuple(map(sum, zip(*v)))
    def neg(v):
        return tuple(-x for x in v)
    unit = vec(dim-1)
    H = vec(6) if finite else unit
    # The positive-h packet doubles most rows; below we accept both scalings.
    e = unit if finite else zero
    U = [vec(i) for i in range(3)]
    P = [vec(3+i) for i in range(3)]
    rows = {neg(vec(i)) for i in range(dim-1)}
    for i in range(3):
        j,k = (i+1)%3,(i-1)%3
        rows.add(add(U[i],neg(U[j]),neg(U[k]),H,e,e))
        rows.add(add(U[i],H,neg(P[i]),neg(P[i])))
        rows.add(add(P[i],neg(U[i]),e))
    lower = [{U[(i-1)%3]} for i in range(3)]
    start = {}
    for ch in order:
        i = 'ABC'.index(ch.upper())
        j,k = (i+1)%3, (i-1)%3
        if ch.isupper():
            start[i] = set(lower[i])
        else:
            span = add(U[i],H,neg(P[i]))
            lower[i].update(add(lo,span) for lo in start[i])
        lower[j].update(add(lo,P[i]) for lo in lower[k])
    for j in range(3):
        roof = add(U[j],U[(j-1)%3],H)
        rows.update(add(lo,neg(roof)) for lo in lower[j])
    return rows | {add(z,z) for z in rows}


def main():
    source = Path(__file__).with_name('three-active-interval-certificates.json')
    packet = json.loads(source.read_text())
    orders = {''.join(o) for o in itertools.permutations('ABCabc')
              if all(o.index(x)<o.index(x.lower()) for x in 'ABC')}
    assert len(orders) == 90
    result = {}
    for name in ['finite','positive_h']:
        assert set(packet[name]) == orders
        hist, constants = Counter(), []
        for order in sorted(orders):
            constant, terms = packet[name][order]
            assert isinstance(constant,int) and constant>0
            rows = physical_rows(order, name=='finite')
            total = [0]*(8 if name=='finite' else 7)
            for mult,*r in terms:
                assert isinstance(mult,int) and mult>0 and all(type(e) is int for e in r)
                assert tuple(r) in rows
                for j in range(len(total)):
                    total[j] += mult*r[j]
            assert total == [0]*(len(total)-1)+[constant]
            hist[len(terms)] += 1
            constants.append(constant)
        result[name] = {'orders':len(orders),'maximum_contradiction_constant':max(constants),
                        'rows_per_contradiction':dict(sorted(hist.items()))}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
