"""Exact certificate checks for the Q6 one-coordinate obstruction. Standard library only."""
from collections import Counter, deque
from itertools import combinations

MASKS = (0x7EBEB16B, 0x27D7E73D, 0xEB6B7BD6, 0xD764EDFB, 0xDA9627CE, 0xF93CFB9B)
BASE_N = len(MASKS)


def low_vertices(n, i):
    return [x for x in range(1 << n) if not x & (1 << i)]


BASE = {
    (x, i)
    for i, mask in enumerate(MASKS)
    for pos, x in enumerate(low_vertices(BASE_N, i))
    if (mask >> pos) & 1
}


def is_present(x, i, k):
    x &= ~(1 << i)
    if i < BASE_N:
        return ((x & 63), i) in BASE
    return x.bit_count() % 2 == 0


def face_counts(k):
    n = BASE_N + k
    counts = Counter()
    fields = [0, 0]
    edges = sum(is_present(x, i, k) for i in range(n) for x in low_vertices(n, i))
    for x in range(1 << n):
        d = sum(is_present(x, i, k) for i in range(n))
        fields[x.bit_count() % 2] += (2 * d - n) ** 2
    for i, j in combinations(range(n), 2):
        for x in low_vertices(n, i):
            if x & (1 << j):
                continue
            a, c = is_present(x, i, k), is_present(x ^ (1 << j), i, k)
            b, d = is_present(x, j, k), is_present(x ^ (1 << i), j, k)
            total = sum((a, b, c, d))
            key = "2opp" if total == 2 and a == c else str(total)
            counts[key] += 1
    defect = counts["0"] - counts["2opp"]
    assert counts["4"] == 0
    assert sum(fields) == n * 2**n + 8 * defect
    assert edges == (126 + 16 * k) * 2**k
    assert defect == 2**k
    print(f"n={n}, edges={edges}, D={defect}, squares={dict(sorted(counts.items()))}, fields={fields}")


def unique_base_completions():
    for i in range(BASE_N):
        verts = low_vertices(BASE_N, i)
        left = [x for x in verts if x.bit_count() % 2 == 0]
        right = sorted(set(verts) - set(left))
        right_index = {x: j for j, x in enumerate(right)}
        neighbor_mask = [0] * len(left)
        for pos, x in enumerate(left):
            for j in range(BASE_N):
                if i == j:
                    continue
                if is_present(x, j, 0) and is_present(x ^ (1 << i), j, 0):
                    neighbor_mask[pos] |= 1 << right_index[x ^ (1 << j)]
        permitted_right = (1 << len(right)) - 1
        unions = [0] * (1 << len(left))
        optimum, number_of_optima = -1, 0
        for u in range(1 << len(left)):
            if u:
                bit = u & -u
                unions[u] = unions[u - bit] | neighbor_mask[bit.bit_length() - 1]
            size = u.bit_count() + (permitted_right ^ unions[u]).bit_count()
            if size > optimum:
                optimum, number_of_optima = size, 1
            elif size == optimum:
                number_of_optima += 1
        assert number_of_optima == 1 and optimum == MASKS[i].bit_count()
        print(f"direction {i}, chosen={optimum}, number of maximum completions={number_of_optima}")


def verify_matching_core():
    adj = {x: set() for x in range(1 << BASE_N)}
    for x, i in BASE:
        y = x ^ (1 << i)
        adj[x].add(y)
        adj[y].add(x)
    seen = {0}
    queue = deque([0])
    while queue:
        for y in adj[queue.popleft()] - seen:
            seen.add(y)
            queue.append(y)
    assert len(seen) == 64

    def has_matching_after_deleting(a, b):
        mate = {}

        def augment(x, visited):
            for y in adj[x]:
                if y in {a, b} or y in visited:
                    continue
                visited.add(y)
                if y not in mate or augment(mate[y], visited):
                    mate[y] = x
                    return True
            return False

        left = [x for x in adj if x not in {a, b} and x.bit_count() % 2 == 0]
        return all(augment(x, set()) for x in left)

    assert all(has_matching_after_deleting(x, x ^ (1 << i)) for x, i in BASE)
    print("All 64 vertices are connected and each of the 126 retained edges belongs to a perfect matching.")


if __name__ == "__main__":
    unique_base_completions()
    verify_matching_core()
    for k in range(4):
        face_counts(k)
