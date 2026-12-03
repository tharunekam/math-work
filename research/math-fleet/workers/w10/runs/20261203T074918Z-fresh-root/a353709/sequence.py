"""Generate A353709 by the least-unused, disjoint-from-previous-two rule."""
from __future__ import annotations


def sequence(length: int) -> list[int]:
    if length < 0:
        raise ValueError('negative prefix length')
    values = [0, 1][:length]
    # Bit m of used and of each admissibility mask describes candidate m.
    # The current candidate universe is range(capacity), with capacity a power of 2.
    capacity, all_values, used = 2, 3, 3
    zero_bit_masks = [1]
    while len(values) < length:
        forbidden = values[-1] | values[-2]
        possible = all_values ^ used
        bits = forbidden
        while bits and possible:
            low = bits & -bits
            possible &= zero_bit_masks[low.bit_length() - 1]
            bits ^= low
        if not possible:
            previous = capacity
            zero_bit_masks = [x | (x << previous) for x in zero_bit_masks] + [all_values]
            all_values = all_values | (all_values << previous)
            capacity *= 2
            continue
        low = possible & -possible
        values.append(low.bit_length() - 1)
        used |= low
    return values


def reference(length: int) -> list[int]:
    values = [0, 1][:length]
    used = set(values)
    while len(values) < length:
        forbidden = values[-1] | values[-2]
        m = 0
        while m in used or m & forbidden:
            m += 1
        values.append(m)
        used.add(m)
    return values
