"""Test variable-width triangular extensions; integer arithmetic only."""
from math import isqrt


def adjacent_difference(n):
    digits = str(n)
    difference = 0
    for a, b in zip(digits, digits[1:]):
        difference = 10 * difference + abs(ord(a) - ord(b))
    return difference


def triangular_index(n):
    root = isqrt(8 * n + 1)
    return (root - 1) // 2 if root * root == 8 * n + 1 else None


def transfer(m, odd_multiplier):
    return ((8 * m + 1) * odd_multiplier**2 - 1) // 8


if __name__ == '__main__':
    seeds = []
    for i in range(1, 200001):
        m = i * (i + 1) // 2
        d = adjacent_difference(m)
        j = triangular_index(d)
        if j is not None:
            seeds.append((m, d, i, j))
    attempted = 0
    successful = []
    for m, d, i, j in seeds:
        width = len(str(m))
        for h in range(-2, 5):
            if width + h < 3:
                continue
            q = 10**(width + h)
            for a in range(1, 10):
                for s in (-1, 1):
                    multiplier = a * q + s
                    candidate = transfer(m, multiplier)
                    value = adjacent_difference(candidate)
                    output_index = triangular_index(value)
                    attempted += 1
                    if output_index is not None:
                        successful.append((m, i, j, h, a, s, candidate, output_index))
    print('seed index range [1,200000], number of successful source seeds:', len(seeds))
    print('extensions checked:', attempted)
    print('extensions with triangular output:', len(successful))
    for row in successful:
        print(row)
