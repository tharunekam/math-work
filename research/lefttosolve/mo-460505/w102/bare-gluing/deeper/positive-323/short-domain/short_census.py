"""Test unary short hypotheses on the unassigned directions of bare rooted sample 323."""
import argparse
from collections import Counter
import ctypes
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys

SAMPLE = 323
EXCLUDED_DIRECTION = 1446
CHECKER_SHA256 = '9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862'
SOURCE_COMMIT = 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce'


def require(claim, explanation):
    if not claim:
        raise ValueError(explanation)


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode() + b'\n'


def save(path, obj):
    raw = packed(obj)
    if path.exists():
        require(path.read_bytes() == raw, f'Conflicting result at {path}')
    else:
        temp = path.with_suffix('.pending')
        temp.write_bytes(raw)
        temp.replace(path)


def encode(digits):
    value = 0
    for digit in digits:
        require(type(digit) is int and 0 <= digit <= 2, 'Invalid ternary digit')
        value = 3*value + digit
    return value


@lru_cache(maxsize=55000)
def add(a, b):
    x = 0
    for power in (1, 3, 9, 27, 81, 243, 729):
        x += power * (((a//power)%3 + (b//power)%3) % 3)
    return x


def minus(a, b):
    return add(a, add(b, b))


def reconstruct_bare(canonical, geometry):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(geometry.resolve()))
    from verify_wide import source_table
    model = runpy.run_path(str(canonical/'screen-one-bose-orbit.py'))['make_base'](SAMPLE)
    base = {1: 0, 2: 0}
    for triangle in model['long_orbit_seeds']:
        a, b, c = (encode(v) for v in triangle)
        total = add(a, add(b, c))
        for x, y in combinations((a, b, c), 2):
            for difference in (minus(x, y), minus(y, x)):
                require(base.setdefault(difference, total) == total, 'Conflicting line in rooted sample')
    require(base == source_table(canonical, SAMPLE) and len(base) == 218, 'Independent bare reconstruction differs')
    require(all(base[minus(0, d)] == t for d, t in base.items()), 'Missing opposite orientation')
    return base


def classify(table, witness, status):
    a, b, size = witness
    seed = [0, a, b]
    require(len(set(seed)) == 3 and all(0 <= p < 2187 for p in seed), 'Corrupt seed')
    collinear_sum = add(a, b)
    not_collinear = next(([x, y, table[minus(x,y)]] for x, y in combinations(seed, 2)
                         if minus(x,y) in table and table[minus(x,y)] != collinear_sum), None)
    require(not_collinear is not None, 'Claimed triangle is not provably noncollinear')
    points = set(seed)
    joins = []
    # The verifier grows by whole rounds of an unordered-pair traversal, independently
    # of the compiled checker which traverses newly appended points incrementally.
    while len(points) < 28:
        before = len(points)
        for x, y in combinations(sorted(points), 2):
            difference = minus(x, y)
            if difference not in table:
                continue
            z = minus(table[difference], add(x, y))
            if z not in points:
                points.add(z)
                joins.append([x, y, z])
                if len(points) == 28:
                    break
        if len(points) == before:
            break
    require(len(points) == size, 'Independent closure witness differs from checker cardinality')
    result = {'type': 'oversized-triangle' if status == 1 else 'closed-proper-hull',
              'seed': seed, 'noncollinearity_witness': not_collinear, 'joins': joins, 'size': size}
    if status == 1:
        require(size == 28 and len(joins) == 25, 'Oversize witness has incorrect length')
    else:
        require(status == 2 and 3 < size < 27, 'Invalid closed proper subset')
        for x, y in combinations(points, 2):
            difference = minus(x, y)
            require(difference in table and minus(table[difference], add(x, y)) in points,
                    'Closed subset has missing join')
        result['closed_points'] = sorted(points)
        result['verified_pairs'] = size*(size-1)//2
    return result


def check_checkpoint(piece, directions, provenance):
    require(all(piece.get(k) == v for k, v in provenance.items()), 'Scope or checker mismatch')
    require([r['projective_difference'] for r in piece['cases']] == directions, 'Signed range mismatch')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--canonical', type=Path, required=True)
    parser.add_argument('--geometry', type=Path, required=True)
    parser.add_argument('--checker', type=Path, required=True)
    parser.add_argument('--output-directory', type=Path, required=True)
    args = parser.parse_args()
    base = reconstruct_bare(args.canonical, args.geometry)
    require(sha256(args.checker.read_bytes()).hexdigest() == CHECKER_SHA256, 'Unexpected C++ binary')
    so = ctypes.CDLL(str(args.checker.resolve()))
    so.check_partial.argtypes = [ctypes.POINTER(ctypes.c_short), ctypes.POINTER(ctypes.c_int)]
    so.check_partial.restype = ctypes.c_int
    abi_table = (ctypes.c_short*2187)(*(base.get(x, -1) for x in range(2187)))
    witness = (ctypes.c_int*3)()
    require(so.check_partial(abi_table, witness) == 0, 'Bare sample already violates this direct screen')
    representatives = [d for d in range(1,2187) if d < minus(0,d)]
    direction_list = [d for d in representatives if d not in base and d != EXCLUDED_DIRECTION]
    require(len(representatives) == 1093 and EXCLUDED_DIRECTION in representatives and
            EXCLUDED_DIRECTION not in base and len(direction_list) == 983, 'Unexpected domain size')
    provenance = {'sample': SAMPLE, 'source_commit': SOURCE_COMMIT, 'checker_sha256': CHECKER_SHA256,
                  'base_signed_defects_sha256': sha256(packed(sorted(base.items()))).hexdigest(),
                  'function': 'check_partial', 'separately_owned_short_direction': EXCLUDED_DIRECTION,
                  'host_assignments': [], 'ambient_completion_proved': False}
    out = args.output_directory
    out.mkdir(exist_ok=True,parents=True)
    rows, hashes = [], {}
    for start in range(0, len(direction_list), 64):
        chunk = direction_list[start:start+64]
        path = out / f'direct-{start:04d}-{start+len(chunk):04d}.json'
        if path.exists():
            piece = json.loads(path.read_bytes())
        else:
            cases = []
            for d in chunk:
                opposite = minus(0, d)
                require(abi_table[d] == abi_table[opposite] == -1, 'Previous hypothesis left in table')
                abi_table[d] = abi_table[opposite] = 0
                status = so.check_partial(abi_table, witness)
                abi_table[d] = abi_table[opposite] = -1
                require(status in (0,1,2), 'Unexpected direct checker status')
                row = {'projective_difference': d, 'negative': opposite, 'status': status}
                if status:
                    row['physical_certificate'] = classify({**base, d: 0, opposite: 0}, list(witness), status)
                cases.append(row)
            piece = {**provenance, 'index_range_half_open': [start,start+len(chunk)], 'cases': cases}
            save(path, piece)
        check_checkpoint(piece, chunk, provenance)
        rows.extend(piece['cases'])
        hashes[path.name] = sha256(path.read_bytes()).hexdigest()
        print('Durable direct screen',start,start+len(chunk),dict(Counter(r['status'] for r in piece['cases'])),flush=True)
    counts = Counter(r['status'] for r in rows)
    result = {**provenance, 'signed_projective_direction_count': 1093, 'prescribed_projective_directions':109,
              'tested_unassigned_short_hypotheses': len(rows), 'status_histogram':dict(counts),
              'status_codes':{'0':'survived direct necessary test','1':'noncollinear triangle generates 28 distinct points',
                              '2':'fully closed noncollinear hull with cardinality strictly between 3 and 27'},
              'excluded_short_directions':[r['projective_difference'] for r in rows if r['status']],
              'surviving_direct_directions':[r['projective_difference'] for r in rows if not r['status']],
              'interval_sha256':hashes}
    save(out/'direct-complete.json',result)
    print('COMPLETE',dict(counts),flush=True)


if __name__ == '__main__':
    main()
