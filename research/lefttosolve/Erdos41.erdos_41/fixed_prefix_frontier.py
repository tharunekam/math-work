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
    if cap <= row[-1]:
        return
    available = ((1 << (cap + 1)) - (1 << (row[-1] + 1))) & ~mask
    # A candidate x survives the second exclusion precisely when 2x is outside 3A-A.
    twice = 0 if relaxed else reduce(or_, (triples >> a for a in row), 0)
    while available:
        first = available & -available
        available -= first
        x = first.bit_length() - 1
        if not ((twice >> (2*x)) & 1):
            yield x


def check_witness(row):
    sums = list(map(sum, combinations_with_replacement(row, 3)))
    assert len(set(sums)) == len(sums)
    return max(Fraction(x, i**3) for i, x in enumerate(row, 1))


def search(bound, strict, relaxed, emit_book, *, through=19):
    rows = [PREFIX]
    counts = [len(rows)]
    book = []
    for depth in range(15, through + 1):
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
    p.add_argument('--rank', type=int, choices=(20, 21),
                   help='replay the strict optimum and its witness for this longer horizon')
    args = p.parse_args()
    if args.rank is not None and args.book:
        p.error('--book supplies the existing relaxed rank-19 certificate')
    if args.book:
        print(json.dumps(search(Fraction(1), False, True, True), separators=(',', ':')))
    elif args.rank is not None:
        suffix, expected, frontier = {
            20: ((2704,4347,4979,6088,7330,8483), Fraction(7330,6859),
                 [1,110,591,586,124,7,0]),
            21: ((3141,4501,5133,6589,7921,8993,10704), Fraction(3568,3087),
                 [1,256,2878,8706,6806,1835,117,0])
        }[args.rank]
        optimum = check_witness(PREFIX + suffix)
        assert optimum == expected
        counts = search(optimum, True, False, False, through=args.rank)
        assert counts == frontier
        print('rank=', args.rank, 'optimum=', optimum, 'strict frontier=', counts,
              'witness suffix=', list(suffix))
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
