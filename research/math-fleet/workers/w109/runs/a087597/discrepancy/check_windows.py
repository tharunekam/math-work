"""Check the fixed-shift signed transition and unique-predecessor identity."""
from itertools import product


def transform(m):
    word = str(m)
    return int('0' + ''.join(str(abs(int(a) - int(b))) for a, b in zip(word, word[1:])))


for width in (1, 2, 3, 4):
    scale = 10 ** width
    for m in range(1, 10000):
        a = m % 10
        b = (m // (scale // 10)) % 10
        discrepancy = transform(m) - m // scale
        for appended in (0, 1, 5, 9):
            full = 10 * m + appended
            assert transform(full) - full // scale == 10 * discrepancy + abs(a - appended) - b

for width in (2, 3, 4):
    incoming = {}
    for window in product(range(10), repeat=width):
        for a in range(10):
            if abs(window[-1] - a) != window[0]:
                continue
            target = window[1:] + (a,)
            assert target not in incoming
            assert window == (abs(target[-2] - target[-1]),) + target[:-1]
            incoming[target] = window
    assert len(incoming) == 10 ** width

print("All 159,984 decimal appends agree; zero-discrepancy predecessors unique at widths 2, 3, 4.")
