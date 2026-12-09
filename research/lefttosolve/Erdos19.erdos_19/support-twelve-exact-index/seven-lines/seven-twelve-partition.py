"""Exhaust support-twelve seven-line systems via the six-clique pair partition.

The least-uncovered-pair enumeration is adapted from W633's thirteen-supported
verification in math-work ff70dcf4cde5df8b243cc143d306fe7ba953218f.
"""
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path


root = Path(__file__).resolve().parent
examples = json.loads((root / 'models-7.json').read_bytes())
pairs = tuple(itertools.combinations(range(6), 2))
pair_mask = {
    bits: sum(1 << i for i, (a,b) in enumerate(pairs)
              if bits >> a & 1 and bits >> b & 1)
    for bits in range(1, 64) if bits.bit_count() >= 2
}
partition_step = [[bits for bits, mask in pair_mask.items() if mask >> i & 1]
                  for i in range(15)]
labelled_classes = {}
for model_id, family in enumerate(examples):
    missed = [(x,y) for x,y in itertools.combinations(family, 2) if x & y == 0]
    deletions = [b for b in family if all(b in edge for edge in missed)]
    assert len(deletions) == 1
    seventh = deletions[0]
    for perm in itertools.permutations(b for b in family if b != seventh):
        order = perm + (seventh,)
        # The ambient thirteenth point is an isolated column.
        columns = tuple(sorted(sum(((b >> i) & 1) << j for j,b in enumerate(order))
                               for i in range(13)))
        previous = labelled_classes.setdefault(columns, model_id)
        assert model_id == previous

visited = set()
histogram = Counter()
counts = Counter()
private_counts = Counter()
labelled_point_orders = Counter()


def add_seventh(multi):
    sizes = [sum((s >> j) & 1 for s in multi) for j in range(6)]
    ranges = [range(max(0, 3-s), 6-s) for s in sizes]
    for private in itertools.product(*ranges):
        extra = 12 - len(multi) - sum(private)
        if not 0 <= extra <= 5:
            continue
        old_sizes = [a+b for a,b in zip(sizes, private)]
        old_cost = sum(s*(s-1)//2 - 1 for s in old_sizes)
        if old_cost + 2 > 23:
            continue
        counts['private_multiplicities'] += 1
        old = list(multi) + [1 << j for j in range(6) for _ in range(private[j])]
        available = tuple(sorted(set(old)))
        for size in range(max(3, extra), 6):
            if old_cost + size*(size-1)//2 - 1 > 23:
                continue
            for intersections in itertools.combinations(available, size-extra):
                # A repeated pencil-line label violates linearity.
                if any(a & b for a,b in itertools.combinations(intersections, 2)):
                    continue
                counts['complete_labelled_normal_forms'] += 1
                columns = old.copy()
                for s in intersections:
                    columns[columns.index(s)] |= 64
                columns.extend([64]*extra)
                norm = tuple(sorted([0, *columns]))
                assert len(norm) == 13 and norm not in visited
                visited.add(norm)
                histogram[labelled_classes[norm]] += 1
                private_counts[extra] += 1
                # Assign coordinate labels to repeated column types before taking the six-clique labels off.
                kernel = math.prod(math.factorial(freq) for freq in Counter(norm).values())
                labelled_point_orders[labelled_classes[norm]] += math.factorial(12) // kernel


def partition(left, multi):
    if left == 0:
        counts['six_clique_pair_partitions'] += 1
        add_seventh(multi)
        return
    if len(multi) >= 12:
        return
    first = (left & -left).bit_length() - 1
    for s in partition_step[first]:
        covered = pair_mask[s]
        if covered & left == covered:
            partition(left ^ covered, multi + (s,))


partition((1 << 15) - 1, ())
assert visited == set(labelled_classes)
assert len(histogram) == len(examples) == 48
assert 0 not in private_counts
provenance = []
for i in range(len(examples)):
    assert labelled_point_orders[i] % math.factorial(6) == 0
    labelled = labelled_point_orders[i] // math.factorial(6)
    assert math.factorial(12) % labelled == 0
    provenance.append(dict(model=i, automorphismOrder=math.factorial(12)//labelled,
                           labelledPointFamilies=labelled))
total_labelled = sum(row['labelledPointFamilies'] for row in provenance)
assert total_labelled == 3408063120
stream = ''.join(','.join(map(str, cols))+'\n' for cols in sorted(visited))
print(json.dumps(dict(support=12,classes=len(histogram),census=counts,countsByModel=[
    histogram[i] for i in range(len(examples))], privatePointsByLabelledForm=sorted(private_counts.items()),
    labelledFamiliesOnNamedSupport=total_labelled, labelledFamiliesWithFreeHole=13*total_labelled, automorphismOrders=dict(sorted(Counter(row["automorphismOrder"] for row in provenance).items())), orbitSizes=provenance,
    sha256=hashlib.sha256(stream.encode()).hexdigest()),indent=2))
