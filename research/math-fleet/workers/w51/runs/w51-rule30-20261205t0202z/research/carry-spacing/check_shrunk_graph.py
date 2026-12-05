"""Check white boundaries after solving for successive forced interior bits."""
from check_white_spacing import check_result, component_pairs
import sys


def step(x):
    return (x << 2) ^ (x | (x << 1))


def viable(width):
    candidates = [0]
    for age in range(1, (width - 1) // 2 + 1):
        pivot = width - 2 * age
        free_bit = 1 << (pivot + 1)
        next_candidates = []
        for state in candidates:
            for choice in (state, state | free_bit):
                cell = choice >> pivot
                for _ in range(age):
                    cell = step(cell)
                value = (cell >> (2 * age)) & 1
                next_candidates.append(choice | (value << pivot))
        candidates = next_candidates
    if width % 2 == 0:
        candidates += [s | 2 for s in candidates]
    # Convert physical position 1 to the low bit.
    return {s >> 1 for s in candidates}


def certificate(width):
    mask = (1 << (width - 1)) - 1
    candidates = viable(width)
    assert len(candidates) == 1 << (width // 2)
    graph = {}
    for state in candidates:
        new = step(state)
        if new & (mask + 1):
            graph[state] = []
        else:
            first = new & mask
            graph[state] = [s for s in (first, first ^ 1) if s in candidates]
    return len(candidates), component_pairs(graph)


if __name__ == "__main__":
    end = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    for width in range(2, end + 1):
        count, cycles = certificate(width)
        check_result(width, cycles)
        print(width, count, cycles, flush=True)
