"""Classify both flanks and check the finite sampling optimization through age 18."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


ages = (3, 5, 8, 12, 14, 16, 18)
western_codes = {12, 59, 76, 103, 120}
mask = (1 << 19) - 1
left, right = [1], [1]
for _ in range(512+19):
    l, r = left[-1], right[-1]
    left.append(((l << 2) ^ ((l << 1) | l)) & mask)
    right.append((r ^ ((r << 1) | (r << 2))) & mask)
assert left[20] == left[24] and right[0] == right[256]


def pattern(table, position, sample_ages):
    return sum(((table[position+age] >> age) & 1) << i
               for i, age in enumerate(sample_ages))


left_codes = {pattern(left, d, ages) for d in range(1,24)}
right_codes = {pattern(right, d, ages) for d in range(256)}
assert left_codes == western_codes and left_codes.isdisjoint(right_codes)
left_words = {pattern(left, d, range(19)) for d in range(1,24)}
right_words = {pattern(right, d, range(19)) for d in range(256)}
assert len(left_words) == 5 and len(right_words) == 256
differences = {a ^ b for a in left_words for b in right_words}
assert 0 not in differences and all(not (m & 1) for m in differences)
minimal_differences = [x for x in differences
                       if all(x == y or (x & y) != y for y in differences)]


def distinguishes(indices):
    chosen = sum(1 << age for age in indices)
    return all(chosen & diff for diff in minimal_differences)


sets_tested = 0
for size in range(8):
    solutions = []
    for trial in combinations(range(1,19), size):
        sets_tested += 1
        if distinguishes(trial):
            solutions.append(trial)
    if solutions:
        break
assert size == 7 and len(solutions) == 5 and ages in solutions

row = {0}
physical = []
for t in range(512+19):
    physical.append(row)
    row = {x for x in range(-t-1,t+2)
           if ((x-1 in row) != ((x in row) or (x+1 in row)))}
for z in range(-512,513):
    d, model = abs(z), left if z < 0 else right
    for j in range(19):
        assert (z in physical[d+j]) == bool((model[d+j] >> j) & 1)
    observed = sum((z in physical[d+j]) << i for i,j in enumerate(ages))
    assert (observed in western_codes) == (z < 0)
assert all((-256 in physical[256+j]) == (256 in physical[256+j]) for j in range(18))
assert (-256 in physical[274]) != (256 in physical[274])

source = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30ArrivalSign.lean'
# Extract the finite physical pairs from the Lean certificate and replay its
# lower bound using the opposite edge recurrences above.
from ast import literal_eval
import re
source_text = source.read_text()
section = source_text.split('private def witnesses : List Witness := [', 1)[1].split('private def correctWitness', 1)[0]
certificate = []
for i, e, ages_literal in re.findall(r'⟨(\d+), (\d+), (\[[\d, ]+\])⟩', section):
    age_set = literal_eval(ages_literal)
    w, e = int(i)+1, int(e)+1
    diff = pattern(left, w, range(19)) ^ pattern(right, e, range(19))
    assert diff == sum(1 << j for j in age_set)
    certificate.append(diff)
assert len(certificate) == 29

nodes = 0
def cannot_hit(fuel, sets):
    global nodes
    nodes += 1
    if fuel == 0:
        return bool(sets)
    if not sets:
        return False
    first, rest = sets[0], sets[1:]
    for r in range(19):
        if first & (1 << r):
            if not cannot_hit(fuel-1, [d for d in rest if not d & (1 << r)]):
                return False
    return True

assert cannot_hit(6, certificate)

print(json.dumps({
    'source_sha256': sha256(source.read_bytes()).hexdigest(),
    'sample_ages': ages, 'western_codes': sorted(left_codes),
    'eastern_codes_count': len(right_codes),
    'western_complete_prefixes': len(left_words), 'eastern_complete_prefixes': len(right_words),
    'direct_sites': 1025, 'direct_spacetime_comparisons': 1025*19,
    'sharp_pair': [-256,256], 'first_distinguishing_age': 18,
    'minimum_samples_through_age_18': size, 'minimality_witness_pairs': len(certificate),
    'minimality_search_nodes': nodes,
    'candidate_subsets_tested': sets_tested,
    'minimum_sampling_sets': solutions, 'kernel_checked': False,
}, indent=2))
