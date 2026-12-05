"""Replay Krattenthaler's bounded hook–content bijection, arXiv:math/9807068.

Run this file to check independently generated bounded tableau/hook pairs and
content tabloids on the indicated shapes.  Rows and columns are zero-based.
"""
from itertools import product
from random import Random


def diagram(shape):
    return sorted(((i, j) for i, row in enumerate(shape) for j in range(row)),
                  key=lambda cell: (cell[1], cell[0]))


def forward(shape, content):
    cells = diagram(shape)
    table = dict(content)
    hook = dict.fromkeys(cells, 0)
    for row, col in reversed(cells):
        i, j = row, col
        special = table[i, j]
        while True:
            right = table.get((i, j + 1))
            down = table.get((i + 1, j))
            if (right is None or special <= right) and (down is None or special < down):
                break
            if down is None or (right is not None and right + 1 < down):
                table[i, j] = right + 1
                j += 1
            else:
                table[i, j] = down - 1
                i += 1
            table[i, j] = special
        for k in range(row, i):
            hook[k, col] = hook[k + 1, col] + 1
        hook[i, col] = col - j
    return table, hook


def backwards_path(table, start, target):
    i, j = start
    row, col = target
    path = [(i, j)]
    while (i, j) != target:
        left = table.get((i, j - 1)) if j > col else None
        above = table.get((i - 1, j))
        if left is None and above is None:
            raise ValueError("reverse path missed its pivot")
        if above is None or (left is not None and left - 1 > above):
            j -= 1
        else:
            i -= 1
        if i < row:
            raise ValueError("reverse path crossed above its pivot")
        path.append((i, j))
    return path


def path_key(path):
    """Read from pivot to candidate, ordered right < end < down."""
    steps = list(reversed(path))
    return tuple(0 if a[0] == b[0] else 2 for a, b in zip(steps, steps[1:])) + (1,)


def inverse(shape, tableau, offsets):
    cells = diagram(shape)
    table = dict(tableau)
    hook = dict(offsets)
    for row, col in cells:
        paths = [backwards_path(table, (k, col - hook[k, col]), (row, col))
                 for k in range(row, len(shape)) if (k, col) in hook and hook[k, col] <= 0]
        path = min(paths, key=path_key)
        special = table[path[0]]
        for (i, j), (y, x) in zip(path, path[1:]):
            table[i, j] = table[y, x] + (1 if y < i else -1)
        table[row, col] = special
        for k in range(path[0][0], row, -1):
            hook[k, col] = hook[k - 1, col] - 1
        hook[row, col] = 0
    assert not any(hook.values())
    return table


def is_tableau(cells, table, alphabet):
    return all(1 <= table[c] <= alphabet and
               ((c[0], c[1] + 1) not in table or table[c] <= table[c[0], c[1] + 1]) and
               ((c[0] + 1, c[1]) not in table or table[c] < table[c[0] + 1, c[1]])
               for c in cells)


def check_small(shape, alphabet):
    cells = diagram(shape)
    hook_ranges = [range(-(shape[i] - j - 1), sum(z > j for z in shape[i + 1:]) + 1)
                   for i, j in cells]
    content_ranges = [range(1 + i - j, alphabet + 1) for i, j in cells]
    count_contents = 0
    for values in product(*content_ranges):
        content = dict(zip(cells, values))
        table, hook = forward(shape, content)
        assert is_tableau(cells, table, alphabet)
        assert all(hook[c] in rng for c, rng in zip(cells, hook_ranges))
        assert sum(content.values()) == sum(table.values()) + sum(hook.values())
        assert inverse(shape, table, hook) == content
        count_contents += 1
    count_pairs = 0
    for tv in product(range(1, alphabet + 1), repeat=len(cells)):
        table = dict(zip(cells, tv))
        if not is_tableau(cells, table, alphabet):
            continue
        for hv in product(*hook_ranges):
            hook = dict(zip(cells, hv))
            content = inverse(shape, table, hook)
            assert all(content[c] in rng for c, rng in zip(cells, content_ranges))
            assert forward(shape, content) == (table, hook)
            count_pairs += 1
    assert count_contents == count_pairs
    return count_contents


def test():
    cases = [([],1), ([1],1), ([3],2), ([1,1,1],4), ([2,1],3), ([2,2],3),
             ([3,1],3), ([3,2],3), ([3,1,1],3), ([2,2,1],3), ([3,2,1],3)]
    n = sum(check_small(shape, alphabet) for shape, alphabet in cases)
    rng = Random(270482)
    for shape, alphabet in [([4,3,3,2],7), ([6,6,4,3,1],7), ([9,8,7,6,5,4,3,2,1],10)]:
        cells = diagram(shape)
        for _ in range(100):
            c = {p: rng.randint(1 + p[0] - p[1], alphabet) for p in cells}
            t, h = forward(shape, c)
            assert inverse(shape, t, h) == c
    print(f"{len(cases)} shapes/alphabets; {n} independently enumerated inputs in each direction; 300 random larger inputs")


if __name__ == "__main__":
    test()
