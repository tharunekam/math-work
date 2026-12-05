"""One block-majority algorithm for all densities, including malformed words."""
from collections.abc import Callable, Sequence

Word = tuple[bool, ...]


def enc_nat(n: int) -> Word:
    if n < 0:
        raise ValueError("natural required")
    return tuple(bit for i in range(n.bit_length()) for bit in (True, bool((n >> i) & 1))) + (False, False)


def read_nat(word: Sequence[bool], pos: int) -> tuple[int, int] | None:
    value = 0
    bits = 0
    last = False
    while pos + 1 < len(word):
        first, second = word[pos], word[pos + 1]
        pos += 2
        if not first:
            if second or (bits and not last):
                return None
            return value, pos
        if second:
            value |= 1 << bits
        last = second
        bits += 1
    return None


def lift_test(d: int, test: Callable[[Word], bool], word: Word) -> bool:
    if d < 1:
        raise ValueError("positive source density required")
    field = read_nat(word, 0)
    if field is None:
        return False
    n, pos = field
    field = read_nat(word, pos)
    if field is None:
        return False
    m, pos = field
    if not n or m > (len(word) - pos) // 9:
        return False
    width = d * n
    groups = m // width
    if not groups:
        return False
    header = enc_nat(n) + enc_nat(width)
    boundaries: list[tuple[int, int]] = []
    block_start = pos
    for j in range(m):
        for _ in range(3):
            if pos == len(word):
                return False
            field = read_nat(word, pos + 1)
            if field is None:
                return False
            variable, pos = field
            if variable >= n:
                return False
        if (j + 1) % width == 0:
            boundaries.append((block_start, pos))
            block_start = pos
    if pos != len(word):
        return False
    votes = sum(test(header + word[start:end]) for start, end in boundaries)
    return 2 * votes >= groups
