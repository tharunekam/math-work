"""Find all reachable digit-carry states for (4*10^width +/- 1) homotheties."""
from collections import defaultdict, deque
from itertools import product


def differences(n):
    decimal = str(n)
    return int(''.join(str(abs(int(a)-int(b))) for a, b in zip(decimal, decimal[1:])) or '0')


def initial(unit, quotient, target_quotient, input_sign, output_sign, u, v):
    high_carry, high_digit = divmod(16 * u*u * unit + 2*u*u + quotient, 10)
    mid_carry, mid_digit = divmod(input_sign * u * (8 * unit + 1), 10)
    return (unit, high_digit, mid_digit, high_carry, mid_carry,
            2*v*v + target_quotient, output_sign*v, high_digit, mid_digit)


def following(state, digit, input_sign, output_sign, u, v):
    old, high0, mid0, high_carry, mid_carry, out_high, out_mid, first_high, first_mid = state
    high_carry, high1 = divmod(16 * u*u * digit + high_carry, 10)
    mid_carry, mid1 = divmod(input_sign * u * 8 * digit + mid_carry, 10)
    diff = abs(digit - old)
    out_high, want_high = divmod(16 * v*v * diff + out_high, 10)
    out_mid, want_mid = divmod(output_sign * v * 8 * diff + out_mid, 10)
    if abs(high1 - high0) != want_high or abs(mid1 - mid0) != want_mid:
        return None
    return (digit, high1, mid1, high_carry, mid_carry,
            out_high, out_mid, first_high, first_mid)


def final(state, quotient, target_quotient):
    high, last_high, last_mid, carry_high, carry_mid, out_high, out_mid, first_high, first_mid = state
    return (high != 0 and high == first_mid and carry_mid == quotient and carry_high > 0
            and out_mid // 10 == target_quotient
            and out_mid % 10 == abs(first_high - last_mid)
            and differences(10 * carry_high + last_high) == out_high)


def explore(s, t, quotient, target_quotient, u=1, v=1):
    todo = deque()
    parents = {}
    for digit in range(10):
        state = initial(digit, quotient, target_quotient, s, t, u, v)
        parents[state] = None
        todo.append(state)
    ends = []
    edges = defaultdict(list)
    starts = set(parents)
    while todo:
        state = todo.popleft()
        if final(state, quotient, target_quotient):
            ends.append(state)
        for digit in range(10):
            successor = following(state, digit, s, t, u, v)
            if successor is None:
                continue
            edges[successor].append(state)
            if successor not in parents:
                parents[successor] = state
                todo.append(successor)
    # Enumerate backwards only for productive states. A cycle on such a path
    # represents infinitely many accepted lengths and must be reported.
    words = []
    def recover(state, path, digits):
        if state in path:
            raise RuntimeError(('productive cycle', s, t, quotient, target_quotient, u, v))
        digits += str(state[0])
        if state in starts:
            words.append(int(digits))
        for previous in edges[state]:
            recover(previous, path | {state}, digits)
    for state in ends:
        recover(state, set(), '')
    return len(parents), len(ends), words


def possible_quotients(size, sign):
    return range(-size, 0) if sign < 0 else range(size)


def trial(u, v):
    visited = accepts = 0
    hits = []
    for s, t in product((-1, 1), repeat=2):
        for k in possible_quotients(8*u, s):
            for ell in possible_quotients((4*v+4)//5, t):
                size, n, words = explore(s, t, k, ell, u, v)
                visited += size
                accepts += n
                for w in words:
                    hits.append((w, s, t, k, ell))
    return visited, accepts, hits


if __name__ == '__main__':
    import sys
    maximum = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    for u in range(1, maximum+1):
        for v in range(1, maximum+1):
            count, accepts, hits = trial(u, v)
            print(f'u={u} v={v} visited={count} accepting={accepts} examples={hits[:5]}', flush=True)
