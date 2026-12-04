"""Exact two-prime determinant comparison using all two-row minors of a square."""
from fractions import Fraction
from math import comb
import json


def balanced_square_sum(total, count):
    quotient, remainder = divmod(total, count)
    return (count - remainder) * quotient**2 + remainder * (quotient + 1)**2


def comparison(order):
    pairs = comb(order, 2)
    maximum = Fraction(0)
    maximizer = None
    for total in range(order, order**2 + 1):
        balanced_degrees = balanced_square_sum(total, order)
        pair_products = (total**2 - balanced_degrees) // 2
        minimum_common_total = (balanced_degrees - total) // 2
        minimum_common_squares = balanced_square_sum(minimum_common_total, pairs)
        upper = Fraction(pair_products - minimum_common_squares, pairs)
        if upper > maximum:
            maximum = upper
            maximizer = total
    binary_lower_rank = order.bit_length()
    divisor = 2 ** (order - binary_lower_rank) * 3 ** (binary_lower_rank + 1)
    assert maximum**order < divisor**4
    return {'h': order, 'K': maximizer, 'compound_mean_upper': str(maximum),
            'failed_cut_divisor_lower': divisor}


if __name__ == '__main__':
    print(json.dumps([comparison(h) for h in range(2, 13)], indent=2))
