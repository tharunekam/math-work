"""Decode the full witness list and check every allowed input by template-index masks."""
from itertools import permutations
from math import factorial
from pathlib import Path
from hashlib import sha256
import json

root = Path(__file__).resolve().parent
codes = [int(x) for x in (root / "templates.txt").read_text().splitlines()]
assert len(set(codes)) == len(codes)
start = [0] * 10
transition = [[0] * 10 for _ in range(10)]
end = [0] * 10
records = []

for index, code in enumerate(codes):
    rank, cin = divmod(code, 1024)
    assert 0 <= rank < factorial(10)
    pool = list(range(10))
    partner = []
    for width in range(9, -1, -1):
        choice, rank = divmod(rank, factorial(width))
        partner.append(pool.pop(choice))
    assert sorted(partner) == list(range(10))
    carried = [divmod(a + partner[a] + (cin >> a & 1), 10) for a in range(10)]
    cout = sum(c << a for a, (c, _) in enumerate(carried))
    final = cout.bit_count() - cin.bit_count()
    assert final in (0, 1)
    written = [z for _, z in carried]
    assert set(written + ([final] if final else [])) == set(range(10))
    leading = sum(1 << a for a in range(1, 10) if partner[a] and (final or written[a]))
    records.append([code, partner, cin, cout, final, leading])
    bit = 1 << index
    for a in range(10):
        if not cin >> a & 1:
            start[a] |= bit
        if (leading >> a & 1) and (cout >> a & 1) == final:
            end[a] |= bit
        for b in range(10):
            if a != b and (cout >> a & 1) == (cin >> b & 1):
                transition[a][b] |= bit

# The two halves share exactly one boundary edge. This direct decimal-path replay
# uses neither the profile projection tables nor the search's 120-bit order masks.
from itertools import combinations
split_counts = []
total = 0
witness_hits = [0] * len(codes)
minimum = len(codes)
examples = {}
short_sums = 0
long_sums = 0
all_decimal_digits = set("0123456789")
for lo in combinations(range(10), 5):
    hi = sorted(set(range(10)) - set(lo))
    lows = []
    for a, b, c, d, e in permutations(lo):
        mask = start[a] & transition[a][b] & transition[b][c] & transition[c][d] & transition[d][e]
        lows.append(((a, b, c, d, e), [mask & transition[e][f] for f in range(10)]))
    highs = []
    for f, g, h, i, j in permutations(hi):
        if j:
            high = transition[f][g] & transition[g][h] & transition[h][i] & transition[i][j] & end[j]
            highs.append(((f, g, h, i, j), high))
    count = 0
    for lower, low_masks in lows:
        for upper, high_mask in highs:
            eligible = low_masks[upper[0]] & high_mask
            if not eligible:
                raise ValueError(f"Uncovered input in units-first order: {lower + upper}")
            n_witnesses = eligible.bit_count()
            minimum = min(minimum, n_witnesses)
            idx = (eligible & -eligible).bit_length() - 1
            witness_hits[idx] += 1
            digits = lower + upper
            partner = records[idx][1]
            decimal_n = 0
            decimal_m = 0
            for a in reversed(digits):
                decimal_n = 10 * decimal_n + a
                decimal_m = 10 * decimal_m + partner[a]
            assert 10**9 <= decimal_m < 10**10 and set(str(decimal_m)) == all_decimal_digits
            decimal_sum = decimal_n + decimal_m
            assert set(str(decimal_sum)) == all_decimal_digits
            if decimal_sum < 10**10:
                short_sums += 1
            else:
                long_sums += 1
            if not count:
                examples[''.join(map(str,lo))] = [decimal_n, decimal_m, decimal_n + decimal_m, idx]
            count += 1
    assert count == 120 * (120 if 0 in lo else 96)
    split_counts.append([list(lo), count])
    total += count
assert total == 9 * factorial(9)
(root/'decoded.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
(root/'adjacency.json').write_text(json.dumps({'start':start,'edge':transition,'end':end},separators=(',',':'))+'\n')
result={'target':'oeis-a292570.R1.H1','template_count':len(codes),'decimal_input_count':total,
        'coverage_splits':len(split_counts),'inputs_without_witness':0,
        'minimum_template_witnesses_per_input':minimum,
        'direct_decimal_witness_arithmetic':{'ten_digit_sums':short_sums,'eleven_digit_sums':long_sums},
        'templates_used_as_first_matching_witness':sum(x>0 for x in witness_hits),
        'templates_file_sha256':sha256((root/'templates.txt').read_bytes()).hexdigest(),
        'source_format':'Each newline-delimited value is 1024 times the zero-based Lehmer rank of the ten partner digits, indexed by input digit, plus the ten-bit incoming carry mask indexed by input digit. Both five-place permutations are units-first in this replay.',
        'counts_by_low_digit_set':split_counts,'sample_witness_by_low_digit_set':examples}
(root/'certificate.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v for k,v in result.items() if not k.endswith('digit_set') and k!='source_format'})
