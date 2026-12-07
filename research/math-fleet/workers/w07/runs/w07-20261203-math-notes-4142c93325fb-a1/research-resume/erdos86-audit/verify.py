"""Finite verification of the six-dimensional square-free example, using integer vertex labels."""
from collections import Counter
from itertools import combinations

MASKS = (0x7EBEB16B, 0x27D7E73D, 0xEB6B7BD6, 0xD764EDFB, 0xDA9627CE, 0xF93CFB9B)
HAMILTON = (0, 32, 34, 42, 43, 59, 58, 50, 48, 56, 57, 61, 60, 44, 12, 4,
            36, 37, 33, 35, 39, 38, 46, 14, 10, 8, 40, 41, 45, 13, 5, 1,
            9, 11, 15, 47, 63, 55, 51, 49, 53, 52, 54, 62, 30, 28, 24, 25,
            27, 26, 18, 16, 20, 22, 6, 7, 23, 31, 29, 21, 17, 19, 3, 2)


def endpoints_in_layer(i):
    return [v for v in range(64) if not v & (1 << i)]


layers = [endpoints_in_layer(i) for i in range(6)]
selected = [{v for t, v in enumerate(layer) if (mask >> t) & 1}
            for layer, mask in zip(layers, MASKS)]


def has_edge(v, i):
    return v & ~(1 << i) in selected[i]


assert sorted(HAMILTON) == list(range(64))
for v, w in zip(HAMILTON, HAMILTON[1:] + HAMILTON[:1]):
    assert (v ^ w).bit_count() == 1 and has_edge(v, (v ^ w).bit_length() - 1)

counts = Counter()
for i, k in combinations(range(6), 2):
    for v in layers[i]:
        if v & (1 << k):
            continue
        crossings = (has_edge(v, i) + has_edge(v ^ (1 << k), i),
                     has_edge(v, k) + has_edge(v ^ (1 << i), k))
        counts[tuple(sorted(crossings))] += 1
assert counts == {(0, 0): 1, (0, 1): 36, (1, 1): 15, (1, 2): 188}
degrees = [sum(has_edge(v, i) for i in range(6)) for v in range(64)]
assert sum((2 * d - 6) ** 2 for d in degrees) == 392
print('Edge counts per direction', [len(s) for s in selected])
print('Face counts by sorted parallel-edge multiplicities', sorted(counts.items()))
print('Degree histogram', sorted(Counter(degrees).items()))

for i, layer in enumerate(layers):
    chosen = selected[i]
    rejected = set(layer) - chosen
    graph = {v: {v ^ (1 << k) for k in range(6) if k != i and has_edge(v, k)
                 and has_edge(v ^ (1 << i), k)} for v in layer}
    assert all(graph[v].isdisjoint(chosen) for v in chosen)
    # If every rejected candidate can be matched into the chosen candidates even
    # after deleting any single chosen candidate, each nonempty subset of rejected
    # candidates has strictly more chosen neighbors than its size.
    def match_without(omit):
        owner = {}

        def augment(v, seen):
            for w in sorted(graph[v] & chosen - {omit}):
                if w in seen:
                    continue
                seen.add(w)
                if w not in owner or augment(owner[w], seen):
                    owner[w] = v
                    return True
            return False

        return all(augment(v, set()) for v in sorted(rejected))

    assert all(match_without(omit) for omit in chosen)
    print('Strict Hall certificate for coordinate', i, 'verified')
