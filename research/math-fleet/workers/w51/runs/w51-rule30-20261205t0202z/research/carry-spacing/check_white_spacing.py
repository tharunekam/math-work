"""Check pairs of moving-left Rule 30 strips with two white boundaries."""
from itertools import product
import sys


def components(edges):
    """Iterative Kosaraju decomposition, including isolated vertices."""
    reverse = {vertex: [] for vertex in edges}
    for source, targets in edges.items():
        for target in targets:
            reverse[target].append(source)

    seen = set()
    finish = []
    for root in edges:
        if root in seen:
            continue
        stack = [(False, root)]
        while stack:
            exiting, vertex = stack.pop()
            if exiting:
                finish.append(vertex)
            elif vertex not in seen:
                seen.add(vertex)
                stack.append((True, vertex))
                stack.extend((False, u) for u in edges[vertex] if u not in seen)

    seen.clear()
    for root in reversed(finish):
        if root in seen:
            continue
        group = set()
        stack = [root]
        while stack:
            vertex = stack.pop()
            if vertex in seen:
                continue
            seen.add(vertex)
            group.add(vertex)
            stack.extend(reverse[vertex])
        yield group


def literal_successors(width, state):
    # Physical site 1 is the low bit; both end sites are white.
    bits = [0, *((state >> j) & 1 for j in range(width - 1)), 0]
    if bits[width - 2] ^ bits[width - 1]:
        return []
    next_word = 0
    for j in range(2, width):
        cell = bits[j - 2] ^ (bits[j - 1] | bits[j])
        next_word |= cell << (j - 1)
    return [next_word, next_word | 1]


def component_pairs(graph):
    cycles = []
    for component in components(graph):
        # A physical time shift stays in the original component; two different
        # low bits cannot occur in a component containing only one word.
        if len(component) == 1:
            continue
        states = {
            (u, v) for u, v in product(component, repeat=2) if (u ^ v) & 1
        }
        pairs = {
            s: [t for t in product(graph[s[0]], graph[s[1]]) if t in states]
            for s in states
        }
        for group in components(pairs):
            if len(group) == 1 and not any(s in pairs[s] for s in group):
                continue
            branching = any(
                sum(t in group for t in pairs[s]) > 1 for s in group
            )
            cycles.append((len(group), branching))
    return sorted(cycles)


def exhaustive(width):
    graph = {
        s: literal_successors(width, s) for s in range(1 << (width - 1))
    }
    return component_pairs(graph)


EXPECTED = {5: [2], 21: [4], 23: [10], 26: [4, 4]}


def check_result(width, cycles):
    if 2 <= width <= 40:
        expected = [(length, False) for length in EXPECTED.get(width, [])]
        if cycles != expected:
            raise AssertionError((width, expected, cycles))


if __name__ == "__main__":
    end = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    for width in range(2, end + 1):
        cycles = exhaustive(width)
        check_result(width, cycles)
        print(width, cycles, flush=True)
