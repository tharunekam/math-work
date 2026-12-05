"""Check exact decimal-prefix coverage for each recorded low-transform band."""
import argparse
import json
from pathlib import Path
from minimum_outside import ceiling_index, floor_index, triangle

HERE = Path(__file__).resolve().parent


def load_windows(prefix_path):
    old = json.loads((HERE.parent / "repdigit-neighborhoods" / "coverage.json").read_bytes())
    new = json.loads((HERE / "coverage.json").read_bytes())
    pref = json.loads(prefix_path.read_bytes())
    rows = [(tuple(map(int, row["interval"])), row["hits"])
            for row in old["inclusive_disjoint_windows"] + new["inclusive_disjoint_windows"]]
    rows.extend((tuple(map(int, row["inclusive_indices"])), row["hits"])
                for row in pref["new_intervals"])
    return sorted(rows)


def covered(low, high, ranges):
    cursor = low
    for (a, b), _ in ranges:
        if b < cursor:
            continue
        if a > cursor:
            return False
        cursor = max(cursor, b + 1)
        if cursor > high:
            return True
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--prefix", type=Path, required=True)
    args = parser.parse_args()
    windows = load_windows(args.prefix)
    by_band = []
    for distance in range(5):
        count = 0
        positives = []
        for first_digit in range(1, 10):
            for third_digit in range(10):
                if abs(first_digit - third_digit) != distance:
                    continue
                code = 110 * first_digit + third_digit
                low = ceiling_index(code * 10**21)
                high = floor_index((code + 1) * 10**21 - 1)
                if not covered(low, high, windows):
                    raise ValueError(f"Uncovered triangular input in decimal prefix {code}")
                count += high - low + 1
                for _, hits in windows:
                    positives.extend(tuple(map(int, hit)) for hit in hits if low <= int(hit[0]) <= high)
        if len(set(positives)) != len(positives):
            raise ValueError("A recorded positive is duplicated")
        for n, x, j, d in positives:
            if triangle(n) != x or triangle(j) != d or not distance*10**21 <= d < (distance+1)*10**21:
                raise ValueError("Incorrect positive or band assignment")
        by_band.append(count)
        print("Band", distance, "indices", count, "members", sorted(positives))
    expected = [9975959939, 19245158544, 16359821903, 14041956101, 11935616057]
    if by_band != expected:
        raise ValueError("Integer-square-root prefix counts do not match")
    print("Total exact triangular inputs with D < 5*10^21:", sum(by_band))


if __name__ == "__main__":
    main()
