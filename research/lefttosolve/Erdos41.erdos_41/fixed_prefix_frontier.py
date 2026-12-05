"""Exhaust all extensions of the specified fourteen integers inside rational cubic deadlines."""
from argparse import ArgumentParser
from itertools import combinations_with_replacement
from fractions import Fraction
from functools import reduce
from operator import or_
import json

PREFIX = (0, 1, 4, 26, 38, 83, 126, 300, 393, 546, 769, 1007, 1297, 1566)


def children(row, cap, relaxed):
    # Encode 3A-2A by first forming 3A, then shifting right twice.
    # Two right shifts safely discard negative differences since all terms are nonnegative.
    mask = 1
    for _ in range(3):
        mask = reduce(or_, (mask << a for a in row), 0)
    triples = mask
    for _ in range(2):
        mask = reduce(or_, (mask >> a for a in row), 0)
    for x in range(row[-1] + 1, cap + 1):
        if (mask >> x) & 1:
            continue
        # With x>max(row), the only remaining new/old collision is 2x+a in 3A.
        if not relaxed and any((triples >> (2*x+a)) & 1 for a in row):
            continue
        yield x


def check_witness(row):
    sums = list(map(sum, combinations_with_replacement(row, 3)))
    assert len(set(sums)) == len(sums)
    return max(Fraction(x, i**3) for i, x in enumerate(row, 1))


def search(bound, strict, relaxed, emit_book):
    rows = [PREFIX]
    counts = [len(rows)]
    book = []
    for depth in range(15, 20):
        cap = (bound.numerator * depth**3 - int(strict)) // bound.denominator
        choices = [list(children(row, cap, relaxed)) for row in rows]
        book.append(choices)
        rows = [row + (x,) for row, xs in zip(rows, choices) for x in xs]
        if rows and not relaxed:
            check_witness(rows[0])
        counts.append(len(rows))
    return book if emit_book else counts


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--book', action='store_true')
    args = p.parse_args()
    if args.book:
        print(json.dumps(search(Fraction(1), False, True, True), separators=(',', ':')))
    else:
        for relaxed in [False, True]:
            print('budget=1, relaxed=', relaxed, 'counts=', search(Fraction(1), False, relaxed, False))
        witness = PREFIX + (3313, 3722, 5090, 5665, 7016)
        optimum = check_witness(witness)
        print('19-point witness cost=', optimum, 'row=', list(witness))
        counts = search(optimum, True, False, False)
        print('strictly below witness, exact counts=', counts)
        assert counts[-1] == 0
        w18 = PREFIX + (2704, 3819, 4451, 5693)
        print('18-point witness cost=', check_witness(w18), 'row=', list(w18))
