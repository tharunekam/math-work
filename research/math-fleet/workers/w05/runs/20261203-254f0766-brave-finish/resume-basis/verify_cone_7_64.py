"""Exact arithmetic for the unbounded-height 7/64 fingerprint cone."""
from fractions import Fraction
from math import comb


def main():
    limit = 8192
    denominator_exponent = (limit-1) + 7*(limit-1)//57
    numerator = 0
    for j in range(1,limit):
        h = 7*j//57
        if h < 3:
            continue
        s = j + h
        m = h - 1
        shift = (4**(2*m+1)-1)//3
        stage = shift + 4*comb(s,m)**2 + (1<<h)
        numerator += stage << (denominator_exponent-s)
    # The entropy at 7/64 is strictly below 255/512 bits.
    assert 64**512 < 2**255 * (7**7 * 57**57)**8
    before = Fraction(numerator,1 << denominator_exponent)
    tail = Fraction(6*512,1 << 32)
    assert before + tail < Fraction(3,64)
    print(f'Checked all j < {limit}, finishing exact binary exponent {denominator_exponent}')
    print(f'Partial normalized cost {float(before):.14f}')
    print(f'Upper tail {tail}')
    print(f'Total {float(before+tail):.14f} < 3/64')

if __name__ == '__main__':
    main()
