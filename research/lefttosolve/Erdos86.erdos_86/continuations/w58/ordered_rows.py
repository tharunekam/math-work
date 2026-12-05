"""Exact checks for ordered_rows.md, using only the Python standard library."""

from itertools import combinations
from pathlib import Path
import json

from unit_flip import cube_edges, from_mask, square_free


def shifted(mask, axis, vertices):
    return sum(((mask >> (x ^ (1 << axis))) & 1) << x for x in range(vertices))


def unordered_subsets(n, limit):
    for k in range(limit + 1):
        for subset in combinations(range(n), k):
            yield subset


def ordered_audit(n, graph):
    """Minimize the ordered disagreement sum over all orders by last-axis recursion."""
    assert square_free(n, graph)
    vertices = 1 << n
    rows = [0] * n
    for x, y in graph:
        rows[(x ^ y).bit_length() - 1] |= (1 << x) | (1 << y)
    surplus = [max(2 * mask.bit_count() - vertices, 0) for mask in rows]
    images = [[shifted(mask, axis, vertices) for axis in range(n)] for mask in rows]
    checks = sharp = positive = 0
    for marker in range(n):
        delta = [[(images[a][b] ^ images[a][marker]).bit_count() for b in range(n)]
                 for a in range(n)]
        minimum = {(): 0}
        for subset in unordered_subsets(n, n-1):
            if not subset or marker in subset:
                continue
            costs = []
            for last in subset:
                prefix = tuple(i for i in subset if i != last)
                costs.append(minimum[prefix] + sum(delta[i][last] for i in prefix))
            cost = min(costs)
            minimum[subset] = cost
            left = sum(surplus[i] for i in subset)
            assert left <= vertices + cost
            checks += 1
            sharp += left == vertices + cost
            positive += left > vertices
    return checks, sharp, positive


def quadratic_checks():
    total = biased = 0
    for d in range(1, 5):
        sites = 1 << d
        # Every coefficient mask gives a unique multilinear polynomial of degree at most two.
        monomials = [0] + [1 << i for i in range(d)]
        monomials += [(1 << i) | (1 << j) for i, j in combinations(range(d), 2)]
        polys = [0]
        for term in monomials:
            table = sum(int(x & term == term) << x for x in range(sites))
            polys += [old ^ table for old in polys]
        assert len(set(polys)) == 1 << len(monomials)
        for table in polys:
            total += 1
            imbalance = 2 * table.bit_count() - sites
            if not imbalance:
                continue
            biased += 1
            translates = {sum(((table >> (x ^ a)) & 1) << x for x in range(sites))
                          for a in range(sites)}
            assert len(translates) * imbalance**2 == sites**2
    return total, biased


def one_step_sharpness():
    """Measure the one-sided loss and the two matching numbers by brute force."""
    from unit_flip import matching_number, translated
    lower = {(0, 1), (2, 3)}
    upper = {(2, 3)}
    sites = {0, 1, 2}
    lifted = lower | {(x+4, y+4) for x, y in upper} | {(x, x+4) for x in sites}
    assert square_free(3, lifted)
    t = 2
    loss = len(translated(lower, t) - upper)
    before = matching_number(lower & translated(lower, t))
    after = matching_number(lifted & translated(lifted, t))
    # N=4. The signed lower bound on the new matching size holds with equality.
    assert (loss, before, after) == (1, 2, 2)
    assert after == 2*before + 2*len(sites) - 4 - 4*loss


def main():
    one_step_sharpness()
    print('sharp one-step example: 4 sites, loss 1, matching sizes 2 and 2')
    for n in (2, 3, 7):
        if n == 7:
            raw = json.loads(Path(__file__).with_name('q7_orbit_masks.json').read_text())
            labels = [int(format(int(entry, 16), '0448b')[::-1], 2) for entry in raw['canonical']]
        else:
            labels = range(1 << len(cube_edges(n)))
        graphs = checks = sharp = positive = 0
        for label in labels:
            graph = from_mask(n, label)
            if not square_free(n, graph):
                continue
            c, s, p = ordered_audit(n, graph)
            graphs += 1
            checks += c
            sharp += s
            positive += p
        print(f'Q{n}: graphs={graphs}, marker/subset bounds={checks}, equality={sharp}, '
              f'positive discrepancy required={positive}')
    total, biased = quadratic_checks()
    print(f'quadratic truth tables={total}, nonbalanced translation-orbit identities={biased}')


if __name__ == '__main__':
    main()
