"""Replay complete Farkas certificates for three active tight-six diagonals."""
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path


def unit(i, v=2):
    return tuple(v if j == i else 0 for j in range(5))


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def subtract(x, y):
    return tuple(a-b for a,b in zip(x,y))


def all_orders(motif):
    total = len(motif)+3
    for perm in itertools.permutations('ABC'):
        for slots in itertools.combinations(range(total), 3):
            mark = dict(zip(slots,perm))
            symbols = iter(motif)
            yield ''.join(mark[i] if i in mark else next(symbols) for i in range(total))


def physical_rows(order):
    # Polynomial entries are the coefficients of u_0,u_1,u_2,1,e.
    # All expressions are doubled to keep the marked-position guard integral.
    rows = set()
    for i in range(3):
        rows.add(add(unit(i,-2),add(unit(3,4),unit(4,6))))
        row = [-2,-2,-2,2,4]
        row[i] = 2
        rows.add(tuple(row))
    lower = [{unit((j-1)%3)} for j in range(3)]
    for letter in order:
        if letter in 'ABC':
            phase = 'ABC'.index(letter)
            gap = add(unit(phase,1),unit(3,1))
        else:
            phase = int(letter)
            gap = add(unit(3,2),unit(4,2))
        source, target = (phase-1)%3, (phase+1)%3
        lower[target].update(add(p,gap) for p in lower[source])
    for j,bounds in enumerate(lower):
        upper = add(add(unit(j),unit((j-1)%3)),unit(3))
        rows.update(subtract(p,upper) for p in bounds)
    return rows


def main():
    packed = Path(__file__).with_name('three-active-marked-cycle-certificates.json')
    cert = json.loads(packed.read_text())
    seen = set()
    stats, lens = {}, Counter()
    min_margin, max_den = None, 0
    for motif in ['02102','0120120']:
        count = 0
        for order in all_orders(motif):
            key = motif+'-'+order
            assert key not in seen
            seen.add(key)
            denominator, terms = cert[key]
            assert isinstance(denominator,int) and denominator>0
            legal = physical_rows(order)
            result = [0]*5
            for multiplier, *row in terms:
                assert isinstance(multiplier,int) and multiplier>0 and tuple(row) in legal
                assert all(isinstance(x,int) for x in row)
                for j in range(5):
                    result[j] += multiplier*row[j]
            assert result[:4] == [-denominator]*3+[11*denominator]
            assert result[4] >= 14*denominator
            margin = Fraction(result[4],denominator)
            min_margin = margin if min_margin is None else min(margin,min_margin)
            max_den = max(max_den,denominator)
            lens[len(terms)] += 1
            count += 1
        stats[motif] = count
    assert seen == set(cert) and stats == {'02102':336,'0120120':720}
    print(json.dumps({'motif_order_counts':stats,'all_orders':len(seen),
        'coefficient_denominator_maximum':max_den,'minimum_finite_coefficient':str(min_margin),
        'rows_per_certificate':dict(sorted(lens.items())),'finite_mass_lower_bound':'11/36+7/(6*n)'},
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
