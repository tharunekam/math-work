"""Compare every unary-short canonical C++ decision and first witness against the portable census."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha1, sha256
from itertools import combinations
import json
from pathlib import Path


def need(condition, message):
    if not condition:
        raise ValueError(message)


def add(a, b):
    total = 0
    for place in (1,3,9,27,81,243,729):
        total += place * (((a//place)%3 + (b//place)%3)%3)
    return total


def subtract(a, b):
    return add(a, add(b,b))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('catalogue','checker','census','receipt'):
        parser.add_argument('--'+name, required=True, type=Path)
    args = parser.parse_args()
    catalogue = args.catalogue.read_bytes()
    catalogue_id = sha1(b'blob '+str(len(catalogue)).encode()+b'\0'+catalogue).hexdigest()
    need(catalogue_id == '5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce', 'Changed catalogue')
    specimen = json.loads(catalogue)['survivors'][323]
    archive = json.loads(args.census.read_bytes())
    need(archive['sample_record'] == specimen and archive['sample'] == 323, 'Changed rooted input')
    checksum = sha256(args.checker.read_bytes()).hexdigest()
    need(checksum == '9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862', 'Changed compiled checker')
    lib = ctypes.CDLL(str(args.checker.resolve()))
    lib.check_partial.argtypes = [ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_int)]
    lib.check_partial.restype = ctypes.c_int
    table = (ctypes.c_short*2187)(*([-1]*2187))
    table[1] = table[2] = 0
    for i,j,k in specimen['specification']:
        points = []
        for index,shift in ((i,0),(j,0),(k,1)):
            digits = specimen['rows'][index] + [(specimen['phases'][index]+shift)%3]
            point = sum((3**n)*x for n,x in enumerate(reversed(digits)))
            points.append(point)
        total = add(points[0],add(points[1],points[2]))
        for x,y in combinations(points,2):
            for d in (subtract(x,y),subtract(y,x)):
                need(table[d] in (-1,total), 'Inconsistent prescribed sum')
                table[d] = total
    witness = (ctypes.c_int*3)()
    need(lib.check_partial(table,witness) == 0, 'Bare subtraction test failed')
    expected = {r['direction']:r for r in archive['physical_certificates']}
    directions = [d for d in range(1,2187) if d<subtract(0,d) and table[d]<0 and d!=1446]
    counts = Counter()
    survivors = []
    canonical_rows = []
    for d in directions:
        opposite = subtract(0,d)
        table[d] = table[opposite] = 0
        status = lib.check_partial(table,witness)
        table[d] = table[opposite] = -1
        counts[status] += 1
        if not status:
            need(d not in expected, 'Unexpected canonical survivor')
            survivors.append(d)
        else:
            r = expected[d]
            a,b,size = witness
            need(status == r['code'] and r['certificate']['seed'] == [0,a,b] and size == r['hull_size'],
                 f'Canonical witness mismatch on direction {d}')
            canonical_rows.append([d,status,a,b,size])
    need(survivors == archive['surviving_direct_directions'] and len(directions)==983, 'Changed partition')
    receipt = {'sample':323,'checker_sha256':checksum,'source_commit':archive['input_source_commit'],
               'catalogue_git_blob':catalogue_id,'portable_census_sha256':sha256(args.census.read_bytes()).hexdigest(),
               'tested_directions':len(directions),'matching_cpp_witnesses':canonical_rows,'status_histogram':dict(counts),
               'function':'check_partial','host_assignments':[],'ambient_completion_proved':False}
    args.receipt.write_text(json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n')
    print('All',len(directions),'pinned C++ decisions and all',len(canonical_rows),'first witnesses match.')


if __name__ == '__main__':
    main()
