"""Check the centered second-moment and subwindow inequalities with integers."""
from itertools import combinations
import json


def verify():
    parents = windows = bounds = 0
    for modulus in range(2, 20):
        for size in range(1, modulus+1):
            if size*(size-1) > modulus-1:
                break
            for others in combinations(range(1, modulus), size-1):
                marks = (0,) + others
                used = {(x-y) % modulus for x in marks for y in marks if x != y}
                if len(used) != size*(size-1):
                    continue
                holes = set(range(1, modulus))-used
                counts = [[sum((x-t) % modulus < a for x in marks) for t in range(modulus)]
                          for a in range(modulus+1)]
                parents += 1
                for a in range(1, modulus+1):
                    base = ((size-1)*a*modulus + a*a*(modulus-size*size))*modulus
                    correction = sum(sum((x+h) % modulus < a for x in range(a)) for h in holes)
                    actual = sum((modulus*w-size*a)**2 for w in counts[a])
                    assert actual == base-modulus**2*correction
                    for d in range(1, modulus-a+2):
                        length = a+d-1
                        for y in counts[length]:
                            diff = max(size*a-modulus*y, 0)
                            assert d*modulus*diff**2 <= (modulus-d)*actual
                            bounds += 1
                    windows += len(counts[a])
    return dict(normalized_nonempty_parents=parents, window_counts=windows,
                centered_inequalities=bounds, largest_modulus=19)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
