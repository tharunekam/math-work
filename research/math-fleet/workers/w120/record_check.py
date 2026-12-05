"""Compute every positive score through 99,998 by two independent divisor enumerations."""
import hashlib
import json
from math import isqrt, prod

LIMIT = 99_998


def sieve():
    scores = [0] * (LIMIT + 1)
    digits = [1] + [0] * LIMIT
    for d in range(1, LIMIT + 1):
        digits[d] = (d % 10) * digits[d // 10]
        for m in range(d, LIMIT + 1, d):
            scores[m] += digits[d]
    return scores


def pair_score(n):
    total = 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            q = n // d
            total += prod(map(int, str(d)))
            if q != d:
                total += prod(map(int, str(q)))
    return total


def main():
    scores = sieve()
    for n in range(1, LIMIT + 1):
        if pair_score(n) != scores[n]:
            raise ValueError(f'Divisor enumerations disagree at {n}')
    prior = max(scores[1:LIMIT])
    record = scores[LIMIT]
    assert prior < record
    earlier = [n for n in range(1, LIMIT) if scores[n] == prior]
    divisors = [d for d in range(1, LIMIT + 1) if LIMIT % d == 0]
    digest = hashlib.sha256(b''.join(s.to_bytes(4, 'little') for s in scores[1:])).hexdigest()
    print(json.dumps({'target': LIMIT, 'score': record, 'priorMaximum': prior,
                      'indicesAttainingPriorMaximum': earlier, 'strictGap': record - prior,
                      'positiveInputsCompared': LIMIT, 'targetDivisors': divisors,
                      'targetDivisorDigitsProducts': [prod(map(int, str(d))) for d in divisors],
                      'positiveScoresSHA256_le_u32': digest}, indent=2))


if __name__ == '__main__':
    main()
