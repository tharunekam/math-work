"""Exhaust all whole-direction 304-edge moves from the released Q7 orbit masks."""
import argparse
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

N = 7
ROW = (1 << 64) - 1
LEFT = [v for v in range(64) if v.bit_count() % 2 == 0]
RIGHT = [v for v in range(64) if v.bit_count() % 2]
RI = {v: k for k, v in enumerate(RIGHT)}


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def omit(v, i):
    return (v & ((1 << i) - 1)) | ((v >> (i + 1)) << i)


def insert(v, i):
    return (v & ((1 << i) - 1)) | ((v >> i) << (i + 1))


def edge_id(v, i):
    return 64 * i + omit(v, i)


FACES = [sum(1 << e for e in (edge_id(v, i), edge_id(v ^ (1 << j), i),
                              edge_id(v, j), edge_id(v ^ (1 << i), j)))
         for i, j in combinations(range(N), 2) for v in range(128)
         if not v & ((1 << i) | (1 << j))]
CROSS = [[[(RI[u ^ (1 << d)], (1 << edge_id(insert(u, t), d + (d >= t))) |
          (1 << edge_id(insert(u, t) ^ (1 << t), d + (d >= t))))
          for d in range(6)] for u in LEFT] for t in range(N)]


def maximum_rungs(graph, axis):
    adj = [[v for v, pair in row if graph & pair == pair] for row in CROSS[axis]]
    return maximum_independent(adj, LEFT, RIGHT)


def maximum_independent(adj, left, right):
    """Enumerate maximum independent sets, encoded by the supplied vertex bit indices."""
    owner = [-1] * len(right)

    def augment(u, seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if owner[v] < 0 or augment(owner[v], seen):
                    owner[v] = u
                    return True
        return False

    for u in range(len(left)):
        augment(u, set())
    matched = [(u,v) for v,u in enumerate(owner) if u >= 0]
    match_of_left = {u:k for k,(u,_) in enumerate(matched)}
    match_of_right = {v:k for k,(_,v) in enumerate(matched)}
    m = len(matched)
    base = sum(1 << left[u] for u in range(len(left)) if u not in match_of_left)
    base |= sum(1 << right[v] for v in range(len(right)) if v not in match_of_right)
    forward = [1 << k for k in range(m)]
    force_in = force_out = 0
    for u in range(len(left)):
        for v in adj[u]:
            i, j = match_of_left.get(u), match_of_right.get(v)
            if i is None:
                assert j is not None
                force_in |= 1 << j
            elif j is None:
                force_out |= 1 << i
            else:
                forward[i] |= 1 << j
    for i in range(m):
        for k in range(m):
            if forward[k] & (1 << i):
                forward[k] |= forward[i]
    backward = [sum(1 << k for k in range(m) if forward[k] & (1 << i)) for i in range(m)]
    for i in list(indices(force_in)):
        force_in |= forward[i]
    for i in list(indices(force_out)):
        force_out |= backward[i]
    assert not force_in & force_out
    mask = (1 << m) - 1

    def assignments(yes, no):
        free = mask ^ (yes | no)
        if not free:
            sites = base
            for k,(u,v) in enumerate(matched):
                sites |= 1 << (left[u] if yes & (1 << k) else right[v])
            yield sites
        else:
            k = (free & -free).bit_length() - 1
            if not (forward[k] & no):
                yield from assignments(yes | forward[k], no)
            if not (backward[k] & yes):
                yield from assignments(yes, no | backward[k])

    return len(left) + len(right) - m, assignments(force_in, force_out)


@lru_cache(None)
def site_maps(order):
    image = [0] * 128
    for v in range(1,128):
        bit = v & -v
        image[v] = image[v ^ bit] | (1 << order[bit.bit_length() - 1])
    return [[omit(image[insert(s,i)], old) for s in range(64)] for i,old in enumerate(order)]


def orient(rows, root, order):
    result = 0
    for i, (old, path) in enumerate(zip(order,site_maps(order))):
        shift = omit(root, old)
        row = rows[old]
        reindexed = sum(((row >> (v ^ shift)) & 1) << k for k,v in enumerate(path))
        result |= reindexed << (64*i)
    return result


def canonical(graph):
    rows = [(graph >> (64*i)) & ROW for i in range(N)]
    val = [[(row >> omit(v,i)) & 1 for i,row in enumerate(rows)] for v in range(128)]
    colors = [sum(a) for a in val]
    # Isomorphism-invariant colors narrow the choices of the vertex sent to
    # zero. Each rank is computed from a sorted list, not a hash or labelling.
    for _ in range(3):
        signatures = [(colors[v], tuple(sorted((val[v][j],colors[v ^ (1 << j)])
                       for j in range(N)))) for v in range(128)]
        rank = {s:k for k,s in enumerate(sorted(set(signatures)))}
        colors = [rank[s] for s in signatures]
    frequency = Counter(colors)
    rarest = min(frequency, key=lambda c:(frequency[c],c))
    populations = [row.bit_count() for row in rows]
    best = None
    for root,color in enumerate(colors):
        if color != rarest:
            continue
        buckets = defaultdict(list)
        for i in range(N):
            v = root ^ (1 << i)
            transverse = tuple(sorted((populations[j],val[root][j],val[v][j],
                               colors[v ^ (1 << j)]) for j in range(N) if i != j))
            buckets[populations[i],val[root][i],colors[v],transverse].append(i)
        blocks = [list(permutations(buckets[k])) for k in sorted(buckets)]
        for choice in product(*blocks):
            order = sum(choice, ())
            oriented = orient(rows, root, order)
            if best is None or oriented < best:
                best = oriented
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue',type=Path)
    parser.add_argument('--new-masks',type=Path)
    args = parser.parse_args()
    # The released JSON serializes edge zero as the most significant bit.
    # The working masks and exported new classes use edge zero as bit zero.
    seeds = [int(f'{int(s,16):0448b}'[::-1],2)
             for s in json.loads(args.catalogue.read_text())['canonical']]
    assert len(seeds) == len(set(seeds)) == 180
    known = set()
    memo = {}
    todo = deque()
    for q,g in enumerate(seeds):
        assert g.bit_count() == 304 and all(g & f != f for f in FACES)
        key = canonical(g)
        assert key not in known
        order = tuple((i+q) % 7 for i in reversed(range(7)))
        rotated = orient([(g >> (64*i)) & ROW for i in range(N)],(73*q+19) % 128,order)
        assert canonical(rotated) == key
        known.add(key);memo[g] = key;todo.append(g)
    print('Verified 180 inequivalent 304-edge seed graphs and 180 isometric relabellings.',flush=True)
    original = known.copy()
    move_sizes = Counter()
    made = unchanged = 0
    empty_classes = set()
    new_classes = []
    while todo:
        g = todo.popleft()
        for axis in range(N):
            old = (g >> (64*axis)) & ROW
            optimum, solutions = maximum_rungs(g,axis)
            if optimum != old.bit_count():
                best = next(solutions)
                enlarged = (g & ~(ROW << (64*axis))) | (best << (64*axis))
                raise RuntimeError(f'local optimum {enlarged.bit_count()} on {enlarged:0112x}; '
                                   'catalogue contains a strictly improvable graph')
            count = 0
            encountered_old = False
            for s in solutions:
                assert s.bit_count() == optimum
                h = (g & ~(ROW << (64*axis))) | (s << (64*axis))
                count += 1;made += 1
                if s == old:
                    assert not encountered_old
                    encountered_old = True;unchanged += 1
                key = memo.get(h)
                if key is None:
                    assert h.bit_count() == 304 and all(h & f != f for f in FACES)
                    key = canonical(h);memo[h] = key
                if any(not h & f for f in FACES):
                    empty_classes.add(key)
                if key not in known:
                    known.add(key);new_classes.append(key);todo.append(key)
                    print(f'new class {len(new_classes)}: {key:0112x}',flush=True)
            assert encountered_old
            move_sizes[count] += 1
    if args.new_masks is not None:
        args.new_masks.write_text(''.join(f'{g:0112x}\n' for g in sorted(new_classes)))
    print(f'closed orbits={len(known)} seed orbits={len(original)} new orbits={len(new_classes)}')
    print(f'marked axis searches={sum(move_sizes.values())} rung assignments={made} unchanged={unchanged}')
    print(f'assignments per axis histogram={sorted(move_sizes.items())}')
    print(f'distinct labelled masks examined={len(memo)} orbits with an empty square={len(empty_classes)}')


if __name__ == '__main__':
    main()
