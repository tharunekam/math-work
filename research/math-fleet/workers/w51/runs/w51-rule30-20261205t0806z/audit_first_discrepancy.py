"""Cross-check the dyadic trace statement directly on canonical Rule 30 cells."""
import hashlib
import json
from pathlib import Path


def main():
    width = 19
    maximum = (1 << 10) + 18
    front = 1
    seed = {0}
    saved = {}
    words = []
    checks = 0
    for t in range(maximum + 1):
        words.append(front)
        for j in range(width):
            assert bool((front >> j) & 1) == (j - t in seed), (t, j)
            checks += 1
        if t < width:
            saved[t] = 0 in seed
        if t == maximum:
            break
        seed = {i for i in range(-t - 1, t + 2)
                if ((i-1 in seed) != ((i in seed) or (i+1 in seed)))}
        front = ((front << 2) ^ ((front << 1) | front)) % (1 << width)
    assert words[20] == words[24]
    assert len(set(words[20:24])) == 4 and words[19] != words[23]
    for t in range(20, maximum - 3):
        assert words[t] == words[t + 4]
    for h in range(5, 11):
        diffs = [r for r in range(width) if bool(words[2**h+r] & (1<<r)) != saved[r]]
        assert diffs == [18]
    histogram = {3: 0, 8: 0, 18: 0}
    for d in range(1, 1025):
        expected = 3 if d % 2 else (8 if d % 4 == 2 else 18)
        mismatch = next(r for r in range(width) if bool(words[d+r] & (1<<r)) != saved[r])
        assert expected == mismatch, (d, expected, mismatch)
        histogram[mismatch] += 1
    src = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30FirstDiscrepancy.lean'
    print(json.dumps({'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
           'cellwise_checks':checks, 'time_interval':[0, maximum], 'width':width,
           'cycle_start':20, 'cycle_words':words[20:24],
           'center_prefix':''.join(str(int(saved[r])) for r in range(width)),
           'west_prefix':''.join(str(int(bool(words[32+r] & (1<<r)))) for r in range(width)),
           'dyadic_exponents_tested':list(range(5,11)), 'first_mismatch':18,
           'distances_checked':[1,1024], 'first_mismatch_histogram':histogram, 'kernel_checked':False}, indent=2))


if __name__ == '__main__':
    main()
