"""Classify the nine-point affine Sidon sets in F3^5 and F3^6 up to affine equivalence.

The dual objects are the affine dependence spaces of nine formally labelled points.
Permutation equivalence of these ternary codes is exactly affine equivalence of the sets.
No independent sign changes of the nine coordinates are allowed.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
import json
from math import factorial, prod


def neg(v):
    return tuple(-x % 3 for x in v)


def dot(u, v):
    return sum(x * y for x, y in zip(u, v)) % 3


def independent(cols):
    if len(cols) == 2:
        a, b = cols
        return (a[0] * b[1] - a[1] * b[0]) % 3 != 0
    a, b, c = cols
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])) % 3 != 0


def classify(dim):
    pts = list(product(range(3), repeat=dim))[1:]
    pg = sorted({min(v, neg(v)) for v in pts})
    index = {v: i for i, v in enumerate(pg)}
    hyperplanes = [tuple(i for i, v in enumerate(pg) if not dot(v, f)) for f in pg]
    actions = []
    for cols in permutations(pts, dim):
        if not independent(cols):
            continue
        coords = tuple(zip(*cols))
        images = [tuple(dot(v, row) for row in coords) for v in pg]
        actions.append(tuple((index[min(v, neg(v))], int(v != min(v, neg(v)))) for v in images))
    assert len(actions) == {2: 48, 3: 11232}[dim]
    # Enumerate projective multisets first. A relation generator column may be zero.
    classes = []
    weights = Counter()
    labelled = Counter()
    for zero_count in range(5):
        allowed_profiles = set()
        for columns in combinations_with_replacement(range(len(pg)), 9 - zero_count):
            cnt = [0] * len(pg)
            for x in columns:
                cnt[x] += 1
            # min distance >= 5 iff each projective hyperplane contains at most 4 columns.
            if all(sum(cnt[i] for i in H) + zero_count <= 4 for H in hyperplanes):
                allowed_profiles.add(tuple(cnt))
        while allowed_profiles:
            profile = min(allowed_profiles)
            supp = [i for i, n in enumerate(profile) if n]
            stab = []
            for act in actions:
                target = [0] * len(pg)
                for i in supp:
                    target[act[i][0]] = profile[i]
                image = tuple(target)
                allowed_profiles.discard(image)
                if image == profile:
                    stab.append(act)
            options = set()
            for minus in product(*(range(profile[i] + 1) for i in supp)):
                coeff = [0] * len(pg)
                for i, n in zip(supp, minus):
                    coeff[i] = n
                if all(sum((profile[i] - 2 * coeff[i]) * pg[i][j] for i in supp) % 3 == 0
                       for j in range(dim)):
                    options.add(tuple(coeff))
            while options:
                orientation = min(options)
                oriented_stabilizer = 0
                for act in stab:
                    target = [0] * len(pg)
                    for i in supp:
                        j, swap = act[i]
                        target[j] = profile[i] - orientation[i] if swap else orientation[i]
                    options.discard(tuple(target))
                    oriented_stabilizer += tuple(target) == orientation
                words = [9 - zero_count - sum(profile[i] for i in H) for H in hyperplanes]
                weight5 = words.count(5) # projective nonzero word pairs ±
                weights[weight5] += 1
                automorphisms = (oriented_stabilizer * factorial(zero_count)
                    * prod(factorial(orientation[i]) * factorial(profile[i] - orientation[i]) for i in supp))
                assert factorial(9) % automorphisms == 0
                labelled[weight5] += factorial(9) // automorphisms
                classes.append({'zero_columns': zero_count, 'multiplicities': profile,
                                'negative_columns': orientation, 'weight_five_pairs': weight5,
                                'affine_automorphism_order': automorphisms})
    return {'affine_dimension': 8 - dim, 'kernel_dimension': dim, 'projective_coordinates': pg,
            'affine_classes': len(classes), 'weight_five_histogram': dict(sorted(weights.items())),
            'labelled_histogram': dict(sorted(labelled.items())), 'representatives': classes}


if __name__ == '__main__':
    print(json.dumps([classify(2), classify(3)], separators=(',', ':')))
