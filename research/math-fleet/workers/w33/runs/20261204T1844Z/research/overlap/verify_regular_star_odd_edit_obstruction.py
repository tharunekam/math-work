"""Exact checks of the paired-parity graph plus its missing perfect matching."""

import collections
import itertools
import json
import math
import sys


def pair_parities(x, k):
    return [((x >> (2*j)) ^ (x >> (2*j+1))) & 1 for j in range(k)]


def base_star(x, k):
    p = pair_parities(x, k)
    total = sum(p) & 1
    return sum(1 << (2*j + (total ^ p[j])) for j in range(k))


def mate(x, k):
    p = pair_parities(x, k)
    e = sum(p[2:]) & 1
    h = ((x & 1) ^ ((x >> 2) & 1) ^ (p[0] & p[1]) ^ (e & (p[0] ^ p[1])))
    direction = 1 ^ p[1] ^ e if h == 0 else 2 + (1 ^ p[0] ^ e)
    return x ^ (1 << direction)


def main():
    results = []
    for n in [4, 6, 8]:
        k, size = n // 2, 1 << n
        old = [base_star(x, k) for x in range(size)]
        mates = [mate(x, k) for x in range(size)]
        new = [old[x] | (x ^ mates[x]) for x in range(size)]
        for x in range(size):
            assert mates[x] != x and mates[mates[x]] == x
            assert (x ^ mates[x]).bit_count() == 1
            assert not old[x] & (x ^ mates[x])
            assert old[x].bit_count() == k and new[x].bit_count() == k + 1
            for i in range(n):
                assert ((old[x] >> i) & 1) == ((old[x ^ (1 << i)] >> i) & 1)
                assert ((new[x] >> i) & 1) == ((new[x ^ (1 << i)] >> i) & 1)
        histogram = collections.Counter()
        for x in range(size):
            for i, j in itertools.combinations(range(n), 2):
                if x & ((1 << i) | (1 << j)):
                    continue
                corners = [x, x ^ (1 << i), x ^ (1 << i) ^ (1 << j), x ^ (1 << j)]
                directions = [i, j, i, j]
                old_bits = [(old[corners[t]] >> directions[t]) & 1 for t in range(4)]
                bits = [(new[corners[t]] >> directions[t]) & 1 for t in range(4)]
                assert sum(old_bits) == 2
                assert 2 <= sum(bits) <= 3
                assert sum(mates[corners[t]] == corners[(t+1) % 4] for t in range(4)) <= 1
                if sum(bits) == 3:
                    histogram['3'] += 1
                else:
                    histogram['2_opposite' if bits[0] == bits[2] else '2_adjacent'] += 1
        assert histogram['3'] == (n - 1) * (size // 2)
        assert histogram['2_opposite'] == (k - 2) * (size // 4)
        choices = 0
        legal = 0
        maximum = 0
        for x in range(size):
            missing = ((1 << n) - 1) ^ old[x]
            conflicts = []
            for i, j in itertools.combinations(range(n), 2):
                pair = (1 << i) | (1 << j)
                old_conflict = bool((old[x ^ (1 << i)] >> j) & 1 and (old[x ^ (1 << j)] >> i) & 1)
                assert old_conflict == (missing & pair == pair)
                new_conflict = bool((new[x ^ (1 << i)] >> j) & 1 and (new[x ^ (1 << j)] >> i) & 1)
                assert not old_conflict or new_conflict
                if new_conflict:
                    conflicts.append(pair)
            for mask in range(1 << n):
                choices += 1
                if any(mask & pair == pair for pair in conflicts):
                    continue
                legal += 1
                assert mask.bit_count() <= k + 1
                maximum += mask.bit_count() == k + 1
        results.append({
            'dimension': n, 'vertices': size, 'regular_degree': k + 1,
            'edges': size * (k + 1) // 2, 'added_matching_edges': size // 2,
            'face_histogram': dict(sorted(histogram.items())),
            'defect': -histogram['2_opposite'], 'energy': size * (k + 1) ** 2,
            'all_star_choices_checked': choices, 'legal_star_choices': legal,
            'maximum_cardinality_star_choices': maximum,
            'signed_operator_norm_lower_bound': n - 2,
        })
    print(json.dumps({
        'command': 'python w33-research/overlap/verify_regular_star_odd_edit_obstruction.py',
        'python': sys.version.split()[0], 'exit_status': 0, 'results': results,
        'scope': 'Explicit regular family and every star; no global edge optimum or root theorem claimed.',
    }, indent=2))


if __name__ == '__main__':
    main()
