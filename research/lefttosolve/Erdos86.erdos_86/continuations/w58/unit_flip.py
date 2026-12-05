"""Exact replay for unit_flip.md. Uses only the Python standard library."""

from collections import Counter
from functools import lru_cache
from itertools import combinations


def endpoints(u, v):
    return (u, v) if u < v else (v, u)


@lru_cache(None)
def cube_edges(n):
    return tuple((x, x ^ (1 << i)) for i in range(n) for x in range(1 << n)
                 if not x & (1 << i))


@lru_cache(None)
def cube_squares(n):
    return tuple(frozenset(((x, x | a), (x, x | b),
                            (x | a, x | a | b), (x | b, x | a | b)))
                 for i, j in combinations(range(n), 2)
                 for a, b in [(1 << i, 1 << j)]
                 for x in range(1 << n) if not x & (a | b))


def square_free(n, edges):
    return all(not square <= edges for square in cube_squares(n))


def from_mask(n, mask):
    return {edge for j, edge in enumerate(cube_edges(n)) if mask & (1 << j)}


def translated(edges, t):
    return {endpoints(u ^ t, v ^ t) for u, v in edges}


def adjacencies(edges):
    adjacent = {}
    for u, v in edges:
        if u.bit_count() % 2:
            u, v = v, u
        assert u.bit_count() % 2 == 0 and v.bit_count() % 2 == 1
        adjacent.setdefault(u, []).append(v)
    return adjacent


def matching_number(edges):
    neighbors = adjacencies(edges)
    partner = {}

    def augment(u, seen):
        for v in neighbors[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in partner or augment(partner[v], seen):
                partner[v] = u
                return True
        return False

    for u in neighbors:
        augment(u, set())
    return len(partner)


def independent_number(n, edges):
    # Choose an arbitrary subset of even vertices, then every available odd vertex.
    even = [u for u in range(1 << n) if u.bit_count() % 2 == 0]
    neighbors = adjacencies(edges)
    masks = [sum(1 << v for v in neighbors.get(u, ())) for u in even]
    unions = [0] * (1 << len(even))
    best = 0
    for s in range(1, len(unions)):
        bit = s & -s
        unions[s] = unions[s ^ bit] | masks[bit.bit_length() - 1]
        best = max(best, s.bit_count() - unions[s].bit_count())
    return len(even) + best


def fold(n, edges, axis):
    bit = 1 << axis
    sites = {u for u in range(1 << n) if not u & bit}
    missing = {u for u in sites if (u, u ^ bit) not in edges}
    shared = {edge for edge in edges & translated(edges, bit)
              if edge[0] in sites and edge[1] in sites}
    return sites, missing, shared


def maximum_covered(missing, shared):
    # Weight each matching edge by its number of missing-site endpoints.
    neighbors = list(adjacencies(shared).items())

    @lru_cache(None)
    def best(index, used):
        if index == len(neighbors):
            return 0
        u, choices = neighbors[index]
        value = best(index + 1, used)
        for v in choices:
            if not used & (1 << v):
                weight = int(u in missing) + int(v in missing)
                value = max(value, weight + best(index + 1, used | (1 << v)))
        return value

    return best(0, 0)


def even_quotient(edges, t):
    # Even translations preserve parity, including at the chosen orbit representatives.
    representative = lambda x: min(x, x ^ t)
    return {endpoints(representative(u), representative(v)) for u, v in edges}


def coordinate_gain(n, edges, i):
    _, missing, shared = fold(n, edges, i)
    return len(missing) - matching_number(shared)


def audit(n, graphs):
    unit_checks = even_checks = other_checks = equality = 0
    for edges in graphs:
        assert square_free(n, edges)
        sites_count = 1 << (n - 1)
        for t in range(1, 1 << n):
            intersection = edges & translated(edges, t)
            alpha = independent_number(n, intersection)
            if t.bit_count() == 1:
                sites, missing, shared = fold(n, edges, t.bit_length() - 1)
                assert len(sites) == sites_count
                assert all(u in missing or v in missing for u, v in shared)
                gain = len(missing) - matching_number(shared)
                assert alpha == sites_count + len(missing) - maximum_covered(missing, shared)
                assert 0 <= alpha - sites_count <= gain
                equality += int(gain == 0)
                unit_checks += 1
            elif t.bit_count() % 2 == 0:
                assert (1 << n) - alpha == 2 * matching_number(even_quotient(intersection, t))
                even_checks += 1
            else:
                # Independent enumeration cross-checked against augmenting paths.
                assert (1 << n) - alpha == matching_number(intersection)
                other_checks += 1
    print(f"Q{n}: {len(graphs)} graphs, {unit_checks} unit identities, "
          f"{equality} coordinate-optimal splits, {even_checks} even quotients, "
          f"{other_checks} other translates")


def audit_lifts(n, graphs):
    vertices = 1 << n
    lifts = optimal = projected = 0
    for graph in graphs:
        base_alpha = [independent_number(n, graph & translated(graph, t))
                      for t in range(vertices)]
        for t in range(vertices):
            upper = translated(graph, t)
            shared = graph & upper
            for mask in range(1 << vertices):
                if any((mask >> u) & (mask >> v) & 1 for u, v in shared):
                    continue
                crossings = {x for x in range(vertices) if mask & (1 << x)}
                lifted = graph | translated(upper, vertices) | {
                    (x, x | vertices) for x in crossings
                }
                assert square_free(n + 1, lifted)
                for translation in range(2 * vertices):
                    s = translation % vertices
                    parent = s ^ t if translation & vertices else s
                    intersection = lifted & translated(lifted, translation)
                    alpha = 2 * vertices - matching_number(intersection)
                    assert alpha <= 2 * base_alpha[parent]
                    if translation == t:
                        assert alpha <= vertices + 2 * (base_alpha[t] - len(crossings))
                    projected += 1
                lifts += 1
                optimal += int(len(crossings) == base_alpha[t])
    print(f"Q{n} lifts: {lifts} legal crossings, {optimal} maximizing, "
          f"{projected} projected-translation checks")


def independent_choices(n, edges):
    """Two deterministic maximizing candidates, and an arbitrary small crossing."""
    even = [u for u in range(1 << n) if u.bit_count() % 2 == 0]
    odd = set(range(1 << n)) - set(even)
    neighbors = adjacencies(edges)
    best_size = -1
    best = []
    for mask in range(1 << len(even)):
        chosen = {x for j, x in enumerate(even) if mask & (1 << j)}
        blocked = {y for x in chosen for y in neighbors.get(x, ())}
        candidate = frozenset(chosen | (odd - blocked))
        if len(candidate) > best_size:
            best_size, best = len(candidate), [candidate]
        elif len(candidate) == best_size:
            best.append(candidate)
    return {best[0], best[-1], frozenset(), frozenset(odd)}


def lifted_graph(n, lower, t, crossing):
    high = 1 << n
    return lower | translated(lower, t ^ high) | {(x, x ^ high) for x in crossing}


def audit_anchor():
    # Two successive lifts, including nonmaximal, positive-gain, zero-class
    # and nonzero-class stages. All tests use cross-multiplied integers.
    base_dim = 3
    base_n = 1 << base_dim
    base = from_mask(base_dim, 0xed7)
    base_alpha = [independent_number(base_dim, base & translated(base, u))
                  for u in range(base_n)]
    old_n = 2 * base_n
    checked = improved = zero_class = 0
    for first_t in range(base_n):
        for first_cross in independent_choices(base_dim, base & translated(base, first_t)):
            old = lifted_graph(base_dim, base, first_t, first_cross)

            def project(s):
                return (s % base_n) ^ (first_t if s & base_n else 0)

            for t in range(old_n):
                u = project(t)
                for cross in independent_choices(base_dim + 1, old & translated(old, t)):
                    lifted = lifted_graph(base_dim + 1, old, t, cross)
                    assert square_free(base_dim + 2, lifted)
                    for r in range(2 * old_n):
                        s = r % old_n
                        if project(s ^ (t if r & old_n else 0)) != u:
                            continue
                        intersection = lifted & translated(lifted, r)
                        alpha = 2 * old_n - matching_number(intersection)
                        upper = 2 * (old_n // base_n) * base_alpha[u] + old_n - 2 * len(cross)
                        assert alpha <= upper
                        improved += int(2 * len(cross) > old_n)
                        zero_class += int(u == 0)
                        checked += 1
    print(f"Q3 to Q5 anchor: {checked} class caps, {improved} positive-gain cases, "
          f"{zero_class} zero-class cases")


def audit_noisy_anchor():
    # Change one or two upper-facet edges at each of two stages. Check both
    # the intermediate pullback error counts and the final rational inequality.
    base_dim = 3
    base_n = 1 << base_dim
    base = from_mask(base_dim, 0xed7)
    base_alpha = [independent_number(base_dim, base & translated(base, u))
                  for u in range(base_n)]
    old_n = 2 * base_n
    checked = exceeded_exact = negative_edge_changes = positive_edge_changes = 0

    def perturb(n, facet, seed):
        # Deletions always preserve square-freeness. A replacement can also
        # change the sign of the difference in the scalar edge-count identity.
        present = sorted(facet)
        deleted = present[seed % len(present)]
        variants = [facet - {deleted}]
        for edge in cube_edges(n):
            if edge not in facet and square_free(n, facet | {edge}):
                variants.append(facet | {edge})
                break
        if len(variants) == 1:
            for edge in cube_edges(n):
                if edge not in facet and square_free(n, variants[0] | {edge}):
                    variants.append(variants[0] | {edge})
                    break
        return variants

    for first_t in [0, 3, 7]:
        first_ideal = translated(base, first_t)
        for first_upper in perturb(base_dim, first_ideal, first_t):
            err0 = len(first_ideal ^ first_upper)
            for first_cross in independent_choices(base_dim, base & first_upper):
                old = base | translated(first_upper, base_n) | {
                    (x, x | base_n) for x in first_cross
                }
                assert square_free(base_dim + 1, old)

                def project(s):
                    return (s % base_n) ^ (first_t if s & base_n else 0)

                old_base_edges = {e for e in old if (e[0] ^ e[1]) < base_n}
                old_ideal = base | translated(first_ideal, base_n)
                assert len(old_base_edges ^ old_ideal) == err0
                for t in range(old_n):
                    u = project(t)
                    ideal_upper = translated(old, t)
                    for upper in perturb(base_dim + 1, ideal_upper, t):
                        err1 = len(ideal_upper ^ upper)
                        signed = len(upper) - len(old)
                        positive_edge_changes += int(signed > 0)
                        negative_edge_changes += int(signed < 0)
                        for cross in independent_choices(base_dim + 1, old & upper):
                            lifted = old | translated(upper, old_n) | {
                                (x, x | old_n) for x in cross
                            }
                            final_ideal = old_ideal | translated(old_ideal, t ^ old_n)
                            final_base = {e for e in lifted if (e[0] ^ e[1]) < base_n}
                            assert len(final_base ^ final_ideal) <= 2 * err0 + err1
                            for r in range(2 * old_n):
                                s = r % old_n
                                if project(s ^ (t if r & old_n else 0)) != u:
                                    continue
                                intersection = lifted & translated(lifted, r)
                                ideal_shared = final_ideal & translated(final_ideal, r)
                                actual_base = {e for e in intersection
                                               if (e[0] ^ e[1]) < base_n}
                                assert len(ideal_shared ^ actual_base) <= 4 * err0 + 2 * err1
                                alpha = 2 * old_n - matching_number(intersection)
                                exact_cap = 4 * base_alpha[u] + old_n - 2 * len(cross)
                                assert alpha <= exact_cap + 8 * err0 + 4 * err1
                                exceeded_exact += int(alpha > exact_cap)
                                checked += 1
    assert positive_edge_changes and negative_edge_changes and exceeded_exact
    print(f"Q3 to Q5 perturbed anchor: {checked} caps, {exceeded_exact} exceeding "
          f"the zero-error cap, {positive_edge_changes} enlargements, "
          f"{negative_edge_changes} deletions")


def parity_extension(n, edges):
    r = 1 << n
    return edges | translated(edges, r) | {
        (x, x | r) for x in range(r) if x.bit_count() % 2 == 0
    }


def check_extensions(n, edges, t, wanted_deficits):
    measured = []
    for deficit in wanted_deficits:
        assert square_free(n, edges)
        assert all(coordinate_gain(n, edges, i) == 0 for i in range(n))
        actual = (1 << (n - 1)) - matching_number(edges & translated(edges, t))
        assert deficit == actual
        measured.append(actual)
        edges = parity_extension(n, edges)
        n += 1
    print(f"translate {t}, matching deficits through Q{n - 1}: {measured}")


def main():
    q3 = [edges for h in range(4096) if square_free(3, edges := from_mask(3, h))]
    assert len(q3) == 2902
    q3max = [e for e in q3 if len(e) == 9]
    assert len(q3max) == 8 and max(map(len, q3)) == 9
    audit(3, q3)
    audit_lifts(2, [from_mask(2, h) for h in range(15)])
    audit_lifts(3, q3max)
    audit_anchor()
    audit_noisy_anchor()

    # In a 24-edge Q4 each axis has at least 6 crossings because its two
    # facets have at most 9 edges. Their sum is 24, so every axis has 6.
    q4max = []
    for lower in q3max:
        for upper in q3max:
            facets = lower | translated(upper, 8)
            for crossing in combinations(range(8), 6):
                edges = facets | {(x, x | 8) for x in crossing}
                if square_free(4, edges):
                    q4max.append(edges)
    assert len(q4max) == 8
    q4_example = from_mask(4, 0xd6bddb6d)
    audit(4, q4max + [q4_example])
    q5 = [from_mask(5, h) for h in (
        0x35afdbbee77ddbe47ebc, 0x35afdbbee77ddbe47ebd, 0xb6df79ef7a97e95cbff4
    )]
    assert list(map(len, q5)) == [55, 56, 55]
    audit(5, q5)

    odd_example = from_mask(3, 0xed7)
    assert odd_example in q3max
    star_edges = odd_example & translated(odd_example, 7)
    degrees = Counter(v for edge in star_edges for v in edge)
    assert degrees == Counter({2: 3, 5: 3, 0: 1, 1: 1, 3: 1, 4: 1, 6: 1, 7: 1})
    assert len(q4_example) == 22
    j = q4_example & translated(q4_example, 3)
    cover = {1, 2, 4, 7, 12, 15}
    matching = {(0, 2), (1, 3), (4, 5), (6, 7), (8, 12), (11, 15)}
    assert all(u in cover or v in cover for u, v in j)
    assert matching <= j and len({v for edge in matching for v in edge}) == 12
    check_extensions(3, odd_example, 7, [2, 4, 8, 16, 32, 64])
    check_extensions(4, q4_example, 3, [2] * 5)


if __name__ == "__main__":
    main()
