"""Independently rebuild the original 167076 ternary vector-host placements and replay the new cap / three-plane filtering tier."""
import argparse
import base64
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import zlib

N = 2187


def require(test, message):
    if not test:
        raise ValueError(message)


def small_sum(a, b):
    return (a + b) % 3 + 3 * small_sum(a // 3, b // 3) if a or b else 0


block = [[small_sum(i, j) for j in range(81)] for i in range(81)]


def add(a, b):
    return block[a % 81][b % 81] + 81 * block[a // 81][b // 81]


negative = [add(i, i) for i in range(N)]
rep = [min(i, negative[i]) for i in range(N)]
axes = [i for i in range(1, N) if i == rep[i]]


def join(a, b):
    return {a, b, rep[add(a, b)], rep[add(a, negative[b])]}


def ternary(row):
    v = 0
    for digit in row:
        v = 3 * v + digit
    return v


def initial(catalogue):
    h = [3 * ternary(row) for row in catalogue['rows']]
    p = catalogue['phases']
    native = []
    points = [v + u for v in h for u in range(3)]
    occupied = {rep[add(x, negative[y])] for x, y in combinations(points, 2)}
    for i, j, k in catalogue['specification']:
        a, b, c = h[i] + p[i], h[j] + p[j], h[k] + ((p[k] + 1) % 3)
        s = add(a, add(b, c))
        arms = {rep[add(x, negative[y])] for x, y in combinations((a, b, c), 2)}
        original = arms | {rep[s]}
        require(len(original) == 4, 'native projective line')
        occupied.update(original)
        native.append((s, arms, original))
    return occupied, native


def placements(s, arms, line, occupied):
    spaces, outside_to_space = set(), {}
    for v in axes:
        if v in line:
            continue
        space = frozenset().union(*(join(v, a) for a in line))
        if space in spaces:
            continue
        spaces.add(space)
        external = space - line
        require(len(external) == 9, 'wrong 3-space')
        if not external & occupied:
            outside_to_space.update((a, space) for a in external)
    for v, a in product(sorted(arms), sorted(outside_to_space)):
        space = outside_to_space[a]
        second, third = join(rep[s], a) - {a}, join(a, v) - {v}
        shorts = space - (arms | second | third)
        require(len(shorts) == 4 and len(arms | second | third) == 9, 'local signed template')
        for signed_a, signed_v in product((a, negative[a]), (v, negative[v])):
            cells = ([(d, s) for d in arms] + [(d, signed_a) for d in second] +
                     [(d, signed_v) for d in third] + [(d, 0) for d in shorts])
            yield shorts, cells


def record(mask, cells):
    for d, t in cells:
        k = N * d + t
        mask[k // 8] |= 1 << (k % 8)


def verify(d):
    occupied, native = initial(d['coordinate_catalogue'])
    equal = {tuple(pair) for pair in d['equivalences']}
    old, new = bytearray((N * N + 7) // 8), bytearray((N * N + 7) // 8)
    cap_ids = {(c['i'], c['id']): c for c in d['exclusions_from_cap']}
    counts = [0, 0, 0]
    hits, model = set(), []
    for i, (s, arms, line) in enumerate(native):
        mask = d['previous_rows_by_support'][i]
        prior = base64.b64decode(mask['survivor_bitmap'], validate=True)
        for index, (shorts, cells) in enumerate(placements(s, arms, line, occupied), 1):
            counts[0] += 1
            k = index - 1
            if not (prior[k // 8] & (1 << (k % 8))):
                continue
            counts[1] += 1
            record(old, cells)
            forced = set(shorts) | {1}
            for a, b in equal:
                if {a, b} & forced:
                    forced.update((a, b))
            collinear = {tuple(sorted((x, y, z))) for x, y in combinations(forced, 2)
                         for z in (join(x, y) - {x, y}) & forced}
            if collinear:
                c = cap_ids[i, index]
                require(set(c['native_shorts']) == shorts, 'native-cap witness mismatches row')
                require(set(map(tuple, c['triples'])) == collinear, 'wrong collinear ternary triples')
                hits.add((i, index))
                continue
            if (1297, 1996) in cells:
                model.append([i, index])
                continue
            counts[2] += 1
            record(new, cells)
        require(index == mask['domain'], 'native domain length')
    require(hits == set(cap_ids) and model == [[21, 792]], 'unexpected model or cap indices')
    require(counts == [167076, 70824, 70724], 'wrong population')
    require(sha256(old).hexdigest() == d['earlier_upper_sha'], 'prior upper mask')
    require(sha256(new).hexdigest() == d['native_upper_sha256'], 'new upper mask')
    delta = bytes(o ^ n for o, n in zip(old, new))
    require(delta == zlib.decompress(base64.b64decode(d['bitmask_zlib_base64'])), 'delta bitmap')
    require(sum(v.bit_count() for v in delta) == 24, 'wrong cell count')
    seen = set()
    for orbit in d['proof_of_global_absence']:
        t, a = orbit['t'], orbit['arms'][0]
        line = join(a, rep[t])
        require(line - {rep[t]} == set(orbit['arms']), 'signed orbit geometry')
        common = [[j, u] for j, (_, _, required) in enumerate(native) for u in sorted(line & required)]
        require(common and common == orbit['native_supports_and_common_axes'], 'native forced incidence')
        seen.update((u, t) for u in orbit['arms'])
    claimed = bytearray(len(delta))
    record(claimed, seen)
    require(claimed == delta, 'partial orbit coverage')
    return dict(original=counts[0], prior=counts[1], remaining=counts[2], cap_rejections=len(hits),
                additional_signed_model=model, excluded_global_long_orbits=len(seen) // 3,
                native_upper_sha256=sha256(new).hexdigest(), signed_delta_sha256=sha256(delta).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', nargs='?', type=Path, default=Path(__file__).with_name('native-short-equivalences-and-1996.json'))
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.data.read_text())), sort_keys=True))
