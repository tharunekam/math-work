"""Check every explicit lookup key against the exact archived classifier."""

import hashlib
import json
import math
from pathlib import Path
import re


root = Path(__file__).resolve().parent
source = (root / 'Prime383Cached.lean').read_text()


def array(name):
    match = re.search(r'private def ' + name + r' : Array ℕ := #\[(.*?)\]', source, re.S)
    assert match
    return [int(value, 0) for value in match[1].replace('\n', '').split(',') if value.strip()]


words = array('hintWords')
factors = array('hintFactors')
bins = array('w47FactorBins')
bloom_a = array('w47BloomA')
bloom_b = array('w47BloomB')
primorial = int(re.search(r'private def PRIM : ℕ :=\s*(\d+)', source)[1])
assert len(words) == 1279


def bit(table, modulus, q):
    offset = q % modulus
    return bool((table[offset // 128] >> (offset % 128)) & 1)


def slow(q):
    return (q <= 1 or q > 499 and math.gcd(q, primorial) != 1 or
            q < 2 ** 128 and (q <= 499 or q > 249001) and
            (q > 2 and pow(2, q - 1, q) != 1 or q > 3 and pow(3, q - 1, q) != 1))


def baseline(q):
    g = math.gcd(q, primorial * bins[q % 251])
    return bool(1 < g < q or
                (q <= 1 or q == g or bit(bloom_a, 32611, q) and bit(bloom_b, 32423, q))
                and slow(q))


checked = []
for index, word in enumerate(words):
    if word == 0:
        continue
    q, factor_index = divmod(word, 512)
    assert (q + q // 65536) % 1279 == index
    assert factor_index < len(factors)
    divisor = factors[factor_index]
    answer = 1 < divisor < q and q % divisor == 0
    assert answer == baseline(q), (q, divisor)
    checked.append([index, str(q), str(divisor), answer])
assert len(checked) == 970
assert len({row[1] for row in checked}) == 970
assert sum(row[3] for row in checked) == 749
record = {
    'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'complete_table_slots': len(words),
    'explicit_keys': len(checked),
    'proper_divisor_keys': 749,
    'explicit_negative_keys': 221,
    'all_queried_keys_match_original': True,
    'outside_lookup': 'An unequal key or an empty slot invokes the original residual classifier',
    'rows': checked,
}
(root / 'lookup-replay.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({key: value for key, value in record.items() if key != 'rows'}), flush=True)
