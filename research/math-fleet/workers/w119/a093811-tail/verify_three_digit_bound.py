"""Replay A093811's two small finite certificates and all analytic constants."""
from fractions import Fraction
from math import prod

PARTITIONS = {99:[[0,499,1653],[500,624,1855],[625,749,2071],[750,781,1827],[782,812,2053],[813,874,1853],[875,890,1868],[891,906,2046],[907,937,1428],[938,968,1899],[969,984,1923],[985,992,1963],[993,999,2076]],999:[[0,499,2795],[500,749,3724],[750,812,3799],[813,874,3558],[875,906,3906],[907,937,3247],[938,968,3775],[969,984,3829],[985,992,3883],[993,999,4007]]}
weights = [1] + [prod(map(int, str(n))) for n in range(1, 1000)]


def integer_certificate(limit, rows):
    begin = 0
    for a, b, expected in rows:
        assert a == begin and a <= b
        bound = sum(max(weights[a // q:b // q + 1]) for q in range(1, limit + 1))
        assert bound == expected
        begin = b + 1
    assert begin == 1000
    witness = sum(weights[999 // q] for q in range(1, limit + 1))
    assert max(row[2] for row in rows) == witness
    return witness


head = integer_certificate(99, PARTITIONS[99])
middle = integer_certificate(999, PARTITIONS[999])
assert (head, middle) == (2076, 4007)
for digits in range(3, 8):
    residual = 1 + sum(45**j for j in range(1, digits - 2))
    assert Fraction(middle, 729) + Fraction(residual, 9**digits) < Fraction(15, 2)
band = Fraction(13, 2) * Fraction(5, 9)**2 / (1 - Fraction(5, 9))
large = Fraction(head, 729) + band + Fraction(4193821, 9**8)
assert band == Fraction(325, 72)
assert Fraction(15, 2) - large == Fraction(14101975, 344373768)
assert 2*45 < 15*9 and 2*352 < 15*81
print('sharp cofactor heads', head, middle, 'large-width envelope', large)
