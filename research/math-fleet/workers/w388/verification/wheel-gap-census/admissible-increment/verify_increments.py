"""Enumerate the small admissible diameters and complete primorial wheel periods."""
from itertools import combinations
import json
from pathlib import Path

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19]


def least_diameter(k):
    for d in range(2, 82, 2):
        for mid in combinations(range(2, d, 2), k - 2):
            points = (0, *mid, d)
            if all(len({n % p for n in points}) < p for p in PRIMES if p <= k):
                return {"diam": d, "example": list(points)}
    raise AssertionError(k)


def wheel_answers():
    period = 1
    live = bytearray([1])
    answers = []
    for p in PRIMES:
        period *= p
        live *= p
        live[::p] = bytes(len(live[::p]))
        assert live[1] and live[-1]
        past = -1
        answer = 0
        while True:
            pos = live.find(1, past + 1)
            if pos < 0:
                break
            answer = max(answer, pos - past - 1)
            past = pos
        answers.append(answer)
    return answers


def main():
    expected = json.loads(Path(__file__).with_name("small-tables.json").read_text())
    H = {str(k): least_diameter(k) for k in range(2, 10)}
    Y = wheel_answers()
    rows = []
    for i, x in enumerate(PRIMES):
        for j in range(i + 1, len(PRIMES)):
            k = j - i + 1
            if k <= x:
                gain = Y[j] - Y[i]
                bound = H[str(k)]["diam"]
                assert gain >= bound
                rows.append([x, PRIMES[j], k - 1, gain, bound])
    got = {"primes": PRIMES, "actualY": Y, "H": H, "cases": rows}
    assert got == expected
    print(json.dumps(got, sort_keys=True))


if __name__ == "__main__":
    main()
