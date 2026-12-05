"""Replay finite_actions.md with integer arithmetic. Requires the adjacent unit_flip.py."""

from functools import lru_cache
from itertools import combinations

from unit_flip import cube_edges, from_mask, square_free, translated


@lru_cache(None)
def masks_of_size(vertices, size):
    return tuple(h for h in range(1 << vertices) if h.bit_count() == size)


def permute(mask, permutation):
    return sum(1 << x for x, y in enumerate(permutation) if mask & (1 << y))


def indicators(n, graph):
    return [sum(1 << x for x in range(1 << n)
                if tuple(sorted((x, x ^ (1 << i)))) in graph) for i in range(n)]


def bits(mask, vertices):
    return [(mask >> x) & 1 for x in range(vertices)]


def check(n, graphs, all_blocks=True):
    vertices = 1 << n
    permutations = [[x ^ t for x in range(vertices)] for t in range(vertices)]
    # Include an ordinary vertex permutation that need not preserve cube edges.
    permutations.append([(3 * x + 1) % vertices for x in range(vertices)])
    blocks = list(range(1, 1 << n)) if all_blocks else [(1 << n) - 1]
    common = optimal = fractional = beat_three_quarters = packing_beats = 0
    for graph in graphs:
        assert square_free(n, graph)
        f = indicators(n, graph)
        shifts = [[permute(row, permutations[1 << j]) for j in range(n)] for row in f]
        transformed = [[permute(row, permutation) for row in f] for permutation in permutations]
        ones = [bits(row, vertices) for row in f]
        for block in blocks:
            axes = [i for i in range(n) if block & (1 << i)]
            k = len(axes)
            retained = sum(f[i].bit_count() for i in axes)
            f_sum = [sum(ones[i][x] for i in axes) for x in range(vertices)]
            score = {i: [sum((shifts[i][j] >> x) & 1 for j in axes if j != i)
                         for x in range(vertices)] for i in axes}

            def verify(h, denom, err):
                # h[i] stores numerator values in units of 1/denom.
                lhs = sum(max(0, denom * (f_sum[x] - k) + sum(h[i][x] for i in axes)) ** 2
                          for x in range(vertices))
                rhs = denom * (denom * retained + err)
                assert lhs <= rhs
                assert denom * max(2 * retained - k * vertices, 0) ** 2 <= (
                    vertices * (denom * retained + err)
                )
                # Conditional independent rounding gives exact first and factorial
                # second moments, with respective denominators vertices*d and vertices*d^2.
                first = second = 0
                for x in range(vertices):
                    active = [ones[i][x] * h[i][x] for i in axes]
                    total = sum(active)
                    first += total
                    second += total ** 2 - sum(value ** 2 for value in active)
                assert first >= denom * (2 * retained - k * vertices)
                assert second <= denom * err
                for r in range(1, k + 1):
                    assert 2 * r * denom * first <= second + r * (r + 1) * vertices * denom ** 2
                    assert 2 * r * denom * (2 * retained - k * vertices) <= (
                        r * (r + 1) * vertices * denom + err
                    )

            for predictions in transformed:
                err = sum((predictions[i] ^ shifts[i][j]).bit_count()
                          for i in axes for j in axes if j != i)
                verify({i: bits(predictions[i], vertices) for i in axes}, 1, err)
                common += 1

            predicted = {}
            err = 0
            for i in axes:
                ordered = sorted(range(vertices), key=lambda x: -score[i][x])
                predicted[i] = sum(1 << x for x in ordered[:f[i].bit_count()])
                cost = sum((predicted[i] ^ shifts[i][j]).bit_count() for j in axes if j != i)
                if n <= 3:
                    assert cost == min(
                        sum((h ^ shifts[i][j]).bit_count() for j in axes if j != i)
                        for h in masks_of_size(vertices, f[i].bit_count())
                    )
                err += cost
            verify({i: bits(predicted[i], vertices) for i in axes}, 1, err)
            optimal += 1
            # At rho=3/4, the RHS of the conclusion is too small if
            # 4*err < vertices*(k*k - 3*k), since the error is err/(vertices*k*k).
            beat_three_quarters += int(4 * err < vertices * (k * k - 3 * k))
            packing_beats += int(any((r * k - r * (r + 1)) * vertices > err
                                     for r in range(1, k + 1)))

            h = {i: [score[i][x] + ones[i][x] for x in range(vertices)] for i in axes}
            err = sum(abs(k * ((shifts[i][j] >> x) & 1) - h[i][x]) for i in axes
                      for j in axes if j != i for x in range(vertices))
            verify(h, k, err)
            fractional += 1
    print(f"Q{n}: graphs={len(graphs)}, common-permutation checks={common}, "
          f"optimal predictors={optimal}, fractional predictors={fractional}, "
          f"blocks beating 3/4 (square / integer)={beat_three_quarters}/{packing_beats}")


def parity_graph(n):
    return {(x, y) for x, y in cube_edges(n) if y - x == 1 or x.bit_count() % 2 == 0}


def main():
    q3 = [e for h in range(4096) if square_free(3, e := from_mask(3, h))]
    check(2, [from_mask(2, h) for h in range(15)])
    check(3, q3)
    q3max = [e for e in q3 if len(e) == 9]
    q4max = []
    for lower in q3max:
        for upper in q3max:
            for sites in combinations(range(8), 6):
                edges = lower | translated(upper, 8) | {(x, x | 8) for x in sites}
                if square_free(4, edges):
                    q4max.append(edges)
    assert len(q4max) == 8
    check(4, q4max + [from_mask(4, 0xd6bddb6d)])
    check(5, [from_mask(5, h) for h in (
        0x35afdbbee77ddbe47ebc, 0x35afdbbee77ddbe47ebd, 0xb6df79ef7a97e95cbff4
    )])
    for n in (6, 7, 8):
        graph = parity_graph(n)
        assert 2 * len(graph) == (n + 1) * (1 << (n - 1))
        check(n, [graph], all_blocks=False)
        f = indicators(n, graph)
        vertices = 1 << n
        for i in range(n):
            h = f[i] if i == 0 else (1 << vertices) - 1 - f[i]
            assert all(permute(f[i], [x ^ (1 << j) for x in range(vertices)]) == h
                       for j in range(n) if j != i)
            if n % 2 == 0:
                assert permute(f[i], [x ^ (vertices - 1) for x in range(vertices)]) == h
        print(f"Q{n} alternating example: zero off-diagonal error, equality at r=1")


if __name__ == "__main__":
    main()
