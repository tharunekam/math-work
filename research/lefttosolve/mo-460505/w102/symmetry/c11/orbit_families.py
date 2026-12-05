"""Print inequivalent two-color chord configurations for p=11."""
from itertools import product
from sys import stdout

P = 11

def cross_differences(template):
    color, half_difference, shift = template
    sign = 1 if color == 0 else -1
    return {sign*(shift-half_difference) % P, sign*(shift+half_difference) % P}

def normal(family):
    # Swap the two colors, change the generator by a common unit, and shift
    # the color origins independently. The least shift-zero template supplies
    # an anchor. Other origins with no zero shifts need never be retained.
    representatives = []
    for swap in (0, 1):
        for unit in range(1, P):
            for anchor_color, _, anchor_shift in family:
                offset = -(1-2*anchor_color)*unit*anchor_shift
                representatives.append(tuple(sorted(
                    (color ^ swap, min(unit*d % P, -unit*d % P),
                     (unit*s + (1-2*color)*offset) % P)
                    for color, d, s in family)))
    return min(representatives)

def main():
    templates = list(product(range(2), range(1, 6), range(P)))
    diffs = {t: cross_differences(t) for t in templates}
    representatives = set()
    def extend(family, used_types, used_cross, start):
        representatives.add(normal(family))
        for n in range(start, len(templates)):
            t = templates[n]
            if t[:2] not in used_types and used_cross.isdisjoint(diffs[t]):
                extend(family+[t], used_types | {t[:2]}, used_cross|diffs[t], n+1)
    anchor = (0, 1, 0)
    extend([anchor], {anchor[:2]}, diffs[anchor], 0)
    census = [sum(len(f)==k for f in representatives) for k in range(1,6)]
    assert census == [1,20,179,606,414]
    for f in sorted(representatives, key=lambda x:(len(x),x)):
        print(len(f), *(a for t in f for a in t))

if __name__ == "__main__":
    main()
