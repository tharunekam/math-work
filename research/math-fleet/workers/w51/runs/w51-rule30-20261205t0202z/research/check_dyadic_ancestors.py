"""Exact inverse right-edge profiles used in the seven/fifteen tick comparison."""
from math import lcm


def bit(profile, j):
    head, cycle = profile
    if j < 0:
        return 0
    if j < len(head):
        return int(head[j])
    return int(cycle[(j-len(head)) % len(cycle)])


def parent(profile):
    head, cycle = profile
    output = []
    first_index = {}
    older = previous = 0
    j = 0
    while True:
        if j >= len(head):
            state = ((j - len(head)) % len(cycle), older, previous)
            if state in first_index:
                start = first_index[state]
                break
            first_index[state] = j
        digit = bit(profile, j) ^ (older | previous)
        output.append(str(digit))
        older, previous = previous, digit
        j += 1
    pre = ''.join(output[:start])
    word = ''.join(output[start:])
    while pre and pre[-1] == word[-1]:
        pre = pre[:-1]
        word = word[-1] + word[:-1]
    return pre, word


def verify(ancestor, descendant):
    # Beyond the two left lags and both preperiods, both sides repeat.
    cutoff = max(len(ancestor[0]) + 2, len(descendant[0]))
    period = lcm(len(ancestor[1]), len(descendant[1]))
    for j in range(cutoff + period):
        value = bit(ancestor, j) ^ (bit(ancestor, j-1) | bit(ancestor, j-2))
        assert value == bit(descendant, j)


def main():
    rows = [("1", "0")]
    for _ in range(15):
        earlier = parent(rows[-1])
        verify(earlier, rows[-1])
        rows.append(earlier)
    assert rows[7] == ("", "111000")
    assert rows[15] == ("1", "110000101010")
    for even, k in [(True, 4), (False, 5)]:
        power = 2**k
        first, second = bit(rows[7], power-7), bit(rows[15], power-15)
        assert (first, second) == ((0, 1) if even else (1, 0))
    equal = {
        residue for residue in range(12)
        if bit(rows[7], 36 + residue - 7) == bit(rows[15], 36 + residue - 15)
    }
    assert equal == {2, 6, 11}
    print("All fifteen inverse profiles agree with Rule 30 on their full infinite rows.")
    for s in (7, 15):
        print(f"F^(-{s})(1) prefix {rows[s][0]!r}, cycle {rows[s][1]!r}")


if __name__ == "__main__":
    main()
