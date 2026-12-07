"""Check signed six-role GAP Fourier charging on a genuine B3 row using integers."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json


ROW = [1+x for x in (0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722)]


def triples(values, weights, signs):
    counts = Counter()
    for i,j,k in product(range(len(values)), repeat=3):
        output = signs[0]*values[i] + signs[1]*values[j] + signs[2]*values[k]
        counts[output] += weights[0][i]*weights[1][j]*weights[2][k]
    return counts


def convolution(first, second):
    counts = Counter()
    for x,a in first.items():
        for y,b in second.items():
            counts[x+y] += a*b
    return counts


def box_kernel(directions, lengths):
    kernel = Counter({0: 1})
    denominator = 1
    volume = 1
    support = {0}
    for direction, length in zip(directions, lengths):
        order = 2*length
        factor = {direction*j: order-abs(j) for j in range(1-order,order)}
        kernel = convolution(kernel,factor)
        denominator *= order**2
        volume *= length
        support = {x+direction*j for x in support for j in range(length)}
    return kernel, denominator, volume, support


def correlation(left, right, difference):
    return sum(a * right.get(x-difference,0) for x,a in left.items())


def run():
    flat_sums = [sum(t) for t in combinations_with_replacement(ROW,3)]
    assert len(set(flat_sums)) == len(flat_sums)
    weights = [[(i*(2*r+1)+r*r+1) % 7 for i in range(len(ROW))]
               for r in range(6)]
    examples = []
    checked_queries = 0
    for signs in ((1,1,1,1,1,1),(1,1,-1,1,-1,-1),(-1,1,-1,1,-1,1)):
        left = triples(ROW,weights[:3],signs[:3])
        # Right-side signs are inverted because the histogram lookup takes left-right.
        right = triples(ROW,weights[3:],[-a for a in signs[3:]])
        for directions,lengths in (((1,),(19,)),((5,),(13,)),((2,5),(6,4)),((4,-6,8),(3,4,3))):
            kernel,denom,volume,box = box_kernel(directions,lengths)
            rank = len(directions)
            assert all(kernel[d] * 4**rank * volume >= denom for d in box)
            assert kernel[0] * max(lengths)*2 <= denom
            for shift in (-201,0,81,713,4600):
                near = sum(correlation(left,right,shift+d) for d in box)
                weighted = sum(coef*correlation(left,right,shift+d) for d,coef in kernel.items())
                assert weighted * 4**rank * volume >= near * denom
                checked_queries += 1
                if shift == 81 and len(examples) < 5:
                    examples.append({"signs":list(signs),"directions":list(directions),
                                     "lengths":list(lengths),"target":shift,
                                     "weighted_records_in_box":near,
                                     "kernel_integral_exact":str(Fraction(weighted,denom))})
    return {"row":ROW,"distinct_unordered_triples":len(flat_sums),
            "translation_and_sign_checks":checked_queries,"examples":examples}


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
