"""Check the finite arithmetic and the local and assembled XOR palettes."""

from itertools import combinations
from random import Random


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tri(n):
    return n * (n - 1) // 2


def layout(n, deficit):
    b = (2 * deficit) % 3
    if 8 * b <= deficit:
        return n, (deficit - 8 * b) // 3, b, 0
    total = n + deficit
    b = (2 * total) % 3
    return n + 1, (total - 8 * b) // 3, b, max(1, deficit - 2 * b)


def check_shapes():
    roles = {4: (0, 0, 1, 2), 6: (0, 1, 0, 2, 1, 2)}
    for size, groups in roles.items():
        for mask in range(1 << size):
            selected = [i for i in range(size) if mask >> i & 1]
            colors = {i ^ j for i, j in combinations(selected, 2)}
            loss = tri(len(selected)) - len(colors)
            if size == 4:
                require(loss == 3 * (len(selected) == 4), "four-point shape")
            else:
                require(loss in (0, 3, 8), "six-point loss")
                require((loss == 8) == (len(selected) == 6), "full six-point shape")
                require(loss != 3 or len(selected) >= 4, "partial six-point shape")
            if loss:
                require({groups[i] for i in selected} == {0, 1, 2}, "missing attachment")


def check_budgets():
    holes = [d for d in range(16) if not any(8*b <= d and (d-8*b) % 3 == 0 for b in range(3))]
    require(holes == [1, 2, 4, 5, 7, 10, 13], "small semigroup holes")
    require(all((13 - 8*b) < 0 or (13 - 8*b) % 3 for b in range(3)), "internal gap")
    checked = 0
    for k in range(74, 991):
        for n in range(4*k, 4*k + 3):
            for d in [*range(32), n-4, n-3, n-2]:
                order, a, b, w = layout(n, d)
                require(tri(order) - (3*a + 8*b) == tri(n) - d, "full count")
                require(1 + 3*a + 6*b - w <= order, "vertex budget")
                if w:
                    require(a // w >= 3, "simple graph cycles")
                    require(5*(3*(a // w) - 1) > k + 1, "local cycle budget")
                checked += 1
    return checked


def example(k, delta, n, d):
    target, shift = tri(k) - delta, 13 - delta
    total = tri(n) + shift - d
    require(total > 25 * target and 0 <= d <= n-2, "test instance")
    order, a, b, w = layout(n, d)
    groups = [0]
    blocks = []

    def vertex(group):
        groups.append(group)
        return len(groups) - 1

    def edge_block(left, right):
        blocks.append((left, right, vertex(1), vertex(2)))

    if w:
        for i in range(w):
            length = a // w + (i < a % w)
            vertices = [0] + [vertex(0) for _ in range(length-1)] + [0]
            for left, right in zip(vertices, vertices[1:]):
                edge_block(left, right)
    else:
        for _ in range(a):
            edge_block(0, vertex(0))

    for _ in range(b):
        blocks.append(tuple(vertex(g) for g in (0, 1, 0, 2, 1, 2)))
    require(len(groups) <= order, "constructed vertices")
    groups.extend(i % 3 for i in range(order - len(groups)))
    painted = {}
    for number, block in enumerate(blocks):
        for i, j in combinations(range(len(block)), 2):
            edge = tuple(sorted((block[i], block[j])))
            require(edge not in painted, "supports share an edge")
            painted[edge] = -(8*number + (i ^ j))

    def palette(selected):
        finite = {
            painted.get((u, v), order*u + v)
            for u, v in combinations(sorted(selected), 2)
        }
        attachments = {groups[v] % (shift-1) for v in selected} if shift > 1 else set()
        return len(finite) + len(attachments) + 1

    all_vertices = list(range(order))
    require(palette(all_vertices) == total, "literal full palette")
    rng = Random(147*k + 7*d + delta)
    cases = [set(), {0}, set(all_vertices[:k]), set(all_vertices[:k+1])]
    for size in (k-1, k, k+1):
        cases.append(set(rng.sample(all_vertices, size)))
        cases.append(set(all_vertices[-size:]))
    for role in range(3):
        cases.append({v for v in all_vertices if groups[v] != role})
    require(all(palette(s) != target for s in cases), "literal subset palette")
    return len(cases)


def main():
    check_shapes()
    layouts = check_budgets()
    palettes = sum(
        example(79, delta, 398 + i, d)
        for delta in range(9, 13)
        for i, d in enumerate((0, 1, 2, 4, 5, 7, 10, 13, 16, 159, 390))
    )
    print(f"xor_masks=80 arithmetic_layouts={layouts} literal_full_colorings=44 subset_checks={palettes}")


if __name__ == "__main__":
    main()
