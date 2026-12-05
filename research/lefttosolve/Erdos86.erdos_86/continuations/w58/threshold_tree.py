"""Balanced decision-tree construction with conjunctions as cube edge rows."""
from math import comb


def path_requirements(node):
    """Heap indices start at one. Bit parent-1 selects left (0) or right (1)."""
    mask = values = 0
    while node > 1:
        parent, right = divmod(node,2)
        mask |= 1 << (parent-1)
        values |= right << (parent-1)
        node = parent
    return mask,values


def check(n):
    paths = [path_requirements(i) for i in range(1,n+1)]
    assert all(not (mask >> i)&1 for i,(mask,_) in enumerate(paths))
    stars = [sum(1 << i for i,(mask,wanted) in enumerate(paths) if x & mask == wanted)
             for x in range(1<<n)]
    handshakes = 0
    faces = 0
    for x,star in enumerate(stars):
        handshakes += star.bit_count()
        for i in range(n):
            assert not ((star ^ stars[x^(1<<i)]) & (1<<i))
            if x & (1<<i):
                continue
            for j in range(i):
                if x & (1<<j):
                    continue
                faces += 1
                assert not (star & (1<<i) and star & (1<<j)
                            and stars[x^(1<<j)] & (1<<i) and stars[x^(1<<i)] & (1<<j))
    h = (n+1).bit_length()-1
    extra = n+1-(1<<h)
    assert handshakes == (h << n) + (extra << (n-h))
    assert faces == (comb(n,2) << max(0,n-2))
    if not extra:
        assert all(star.bit_count()==h for star in stars)
    return n,handshakes//2,faces


if __name__ == "__main__":
    for n in (1,2,3,4,5,6,7,10,14,15):
        print("dimension, edges, checked squares", *check(n))
