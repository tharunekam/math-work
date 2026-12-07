"""Decide whether a coefficient-word layer contains a collinear triple or a Cayley K4."""
from functools import lru_cache
from itertools import product
import sys


def find_configuration(word, dimension):
    coefficients = tuple(1 if c == '+' else 2 for c in word)
    rows = 3 if dimension == 2 else 6
    orientations = [(1, 1, 1)] if dimension == 2 else ((1,) + s for s in product((1, 2), repeat=5))
    for signs in orientations:
        streams = [tuple((a * sign) % 3 for a in coefficients) + (0,) for sign in signs]

        @lru_cache(maxsize=None)
        def search(positions):
            if all(p == len(word) for p in positions):
                return ()
            next_symbols = tuple(stream[p] for stream, p in zip(streams, positions))
            for mask in range(1, 2 ** dimension):
                if any(mask >> i & 1 and next_symbols[i] == 0 for i in range(dimension)):
                    continue
                v = tuple(next_symbols[i] if mask >> i & 1 else 0 for i in range(dimension))
                if dimension == 2:
                    current = v + ((v[0] + v[1]) % 3,)
                else:
                    a, b, c = v
                    current = v + ((a - b) % 3, (a - c) % 3, (b - c) % 3)
                if any(value and value != required for value, required in zip(current, next_symbols)):
                    continue
                tail = search(tuple(p + int(bool(value)) for p, value in zip(positions, current)))
                if tail is not None:
                    return (v,) + tail
            return None

        result = search((0,) * rows)
        if result is not None:
            return [''.join('.+-'[column[i]] for column in result) for i in range(dimension)]
    return None


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        for dimension in (2, 3):
            print(arg, dimension, find_configuration(arg, dimension), flush=True)
