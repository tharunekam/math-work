"""Check every accelerated block against all corresponding scalar Rule 30 updates."""
import json


def step(x):
    return (x >> 1) ^ (x | (x << 1))


def check(limit):
    counts = {}
    passed = blocks = ticks = maximum = 0
    witness = None
    for n in range(1, limit):
        x, y, offset, length = n, n, 0, 0
        while True:
            marker = 3*x + (-1 if x & 2 else 1)
            d = (marker & -marker).bit_length()-1
            first = None
            for i in range(d+1):
                if i % 2 == 0 and y % 2 == 0 and first is None:
                    first = i
                y = step(y)
                ticks += 1
            length += 1
            if d % 2 == 0:
                assert first == d
                offset += d
                break
            assert first is None
            for _ in range(d+1):
                x = step(x)
            assert x == y
            passed += 1
            offset += d+1
        blocks += length
        if offset > maximum:
            maximum, witness = offset, n
        counts[length] = counts.get(length, 0)+1
    assert 0 % 2 == 0
    return dict(seeds=limit, successful_jumps=passed, blocks=blocks, direct_ticks=ticks,
                max_time=maximum, witness=witness, block_histogram=counts)


if __name__ == "__main__":
    print(json.dumps(check(2**16), indent=2))
