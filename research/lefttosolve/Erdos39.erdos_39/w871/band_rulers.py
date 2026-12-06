"""Verify a constructive dyadic Sidon packing through scale 113 using Python integers."""

from math import comb, isqrt


BANDS = ((23, 28, 67), (29, 41, 3067), (42, 66, 6860389),
         (67, 113, 27506344456337))


def target(j):
    norm = (j + 2) ** 4
    size = 1 + isqrt(((1 << j) - 1) // norm)
    assert (size - 1) ** 2 * norm < (1 << j) <= size ** 2 * norm
    return size


def is_prime(number):
    if number == 2:
        return True
    if number < 2 or number % 2 == 0:
        return False
    return all(number % d for d in range(3, isqrt(number) + 1, 2))


def greedy_seed(last_j):
    forbidden = set()
    blocks = []
    for j in range(last_j + 1):
        length = 1 << j
        block = []
        used = set()
        for x in range(length):
            new = {x - y for y in block}
            if new.isdisjoint(forbidden) and new.isdisjoint(used):
                block.append(x)
                used.update(new)
                if len(block) == target(j):
                    break
        assert len(block) == target(j)
        assert len(used) == comb(len(block), 2) and not (used & forbidden)
        forbidden.update(used)
        blocks.append(block)
    return blocks


def ruler(p, i):
    return 2 * p * i + i * i % p


def verify():
    blocks = greedy_seed(BANDS[0][0] - 1)
    completed = len(blocks) - 1
    diameter = max(block[-1] - block[0] for block in blocks)
    print(f"Greedy seed through {completed}: {len(blocks)} blocks, max diameter {diameter}.")
    for first, last, prime in BANDS:
        assert first == completed + 1 and is_prime(prime) and diameter < prime
        offset = 0
        for j in range(first, last + 1):
            size = target(j)
            end = offset + size - 1
            assert end < prime
            span = ruler(prime, end) - ruler(prime, offset)
            assert span < 1 << j
            diameter = max(diameter, span)
            offset = end + 1
        print(f"Scales {first}-{last}: p={prime}, indices used={offset}, "
              f"max diameter through band={diameter}.")
        completed = last
    print(f"Verified all {completed + 1} scales; final block size {target(completed)}.")


if __name__ == "__main__":
    verify()
