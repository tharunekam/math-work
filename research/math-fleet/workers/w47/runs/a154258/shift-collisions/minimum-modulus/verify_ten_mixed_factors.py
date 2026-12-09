"""Independent mixed-parity covering calculation using the original Python verifier."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify_sharp_odd_prime_count import fibonacci, options, possible


def main():
    endpoint = 192
    f = fibonacci(2 * endpoint)
    values = [9, 14, 17, 22, 30, 59]
    for t in range(6, endpoint + 1):
        values.append(f[t] ** 2 + f[2 * t - 1])
        if t % 3 == 1:
            values.append(f[t] ** 2 + f[2 * t - 3])
    assert len(set(values)) == len(values) == 255
    groups = options(values, 3000)
    stats = {"nodes": 0, "capacity_cuts": 0}
    possible_cover = possible((1 << len(values)) - 1, 9, groups, stats)
    assert len(groups) == 5148 and not possible_cover
    print(json.dumps(dict(sample=len(values), options=len(groups), budget=9,
                          possible=possible_cover, **stats), sort_keys=True))


if __name__ == "__main__":
    main()
