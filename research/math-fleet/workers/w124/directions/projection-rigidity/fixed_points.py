"""Integer constraints for an involution in a Steiner 2-(66,6,1) design."""
from math import comb
import json


def configurations(f):
    result = []
    pairs = comb(f, 2)
    for n6 in range(pairs // 15 + 1):
        for n4 in range((pairs - 15 * n6) // 6 + 1):
            n2 = pairs - 15 * n6 - 6 * n4
            remainder = (66 - f) // 2 - 2 * n2 - n4
            if remainder < 0 or remainder % 3:
                continue
            n = {0: remainder // 3, 2: n2, 4: n4, 6: n6}
            if any(n[t] and t < f - 12 for t in (0, 2, 4)):
                continue
            if any(n[t] and t > f for t in (2, 4, 6)):
                continue
            admissible = True
            for t in (2, 4, 6):
                if not n[t]:
                    continue
                q, r = divmod(t * n[t], f)
                # Minimum number of intersecting t-line pairs, with these incidences.
                if (f-r) * comb(q, 2) + r * comb(q+1, 2) > comb(n[t], 2):
                    admissible = False
                # Distinct fixed pairs outside the chosen t-line.
                demand = sum((n[s] - (s == t)) * comb(s-1, 2) for s in (2, 4, 6))
                if demand > comb(f-t, 2):
                    admissible = False
            if admissible:
                result.append([n[0], n2, n4, n6])
    return result


if __name__ == '__main__':
    table = {f: configurations(f) for f in range(2, 17, 2)}
    assert table[8] == [[1, 13, 0, 1]]
    assert all(not table[f] for f in (10, 12, 14, 16))
    print(json.dumps(table, indent=2))
