"""Independently derive every certified starting root from the published ruler widths."""
from hashlib import sha256
from io import BytesIO
from math import isqrt
from pathlib import Path
from zipfile import ZipFile
from urllib.request import Request, urlopen
import json

HERE = Path(__file__).resolve().parent


def main():
    receipt = json.loads((HERE/'published-rulers-replay.json').read_text())
    widths = {}
    for item in receipt['archives']:
        local = HERE/item['metadata_url'].rsplit('/',1)[-1]
        if local.is_file():
            archive = local.read_bytes()
        else:
            request = Request(item['metadata_url'], headers={'User-Agent':'Mozilla/5.0'})
            with urlopen(request,timeout=60) as response:
                archive = response.read()
        assert sha256(archive).hexdigest() == item['metadata_zip_sha256']
        with ZipFile(BytesIO(archive)) as z:
            data = z.read(z.namelist()[0])
        for line in data.splitlines():
            n, length, *_ = line.split()
            n, width = int(n), int(length)+1
            if n in widths:
                assert width == widths[n]
            widths[n] = width
    assert set(widths) == set(range(5,4000))
    samples = []
    for count, witness in receipt['selected'].items():
        row = (HERE/f'ruler-{count}.txt').read_bytes()
        assert sha256(row).hexdigest() == witness['line_sha256']
        _, points = row.split(b':')
        marks = list(map(int,points.split()))
        n = int(count)
        assert len(marks)==n and marks[0]==0 and marks[-1]+1==widths[n]
        assert all(a < b for a, b in zip(marks, marks[1:]))
        seen = bytearray(2*marks[-1]+1)
        for i, a in enumerate(marks):
            for b in marks[i:]:
                value = a+b
                assert seen[value] == 0
                seen[value] = 1
        assert sum(seen) == n*(n+1)//2
        samples.append({'marks':n,'unordered_sums_including_doubles':n*(n+1)//2})
    shell_counts = {}
    order = sorted((isqrt(w-1)+1,n) for n,w in widths.items())
    for exp in (9,10,11):
        y = 1<<exp
        gain = []
        j, largest = 0, 0
        for m in range(y,2*y):
            while j < len(order) and order[j][0] <= m:
                largest = max(largest,order[j][1])
                j += 1
            gain.append(max(0,largest-m))
        shell_counts[str(y)] = {str(k): sum(g>=k for g in gain) for k in range(1,17)}
        assert all(shell_counts[str(y)][k]>=v for k,v in receipt['distinct_start_counts_by_shell_and_minimum_surplus'][str(y)].items())
    print(json.dumps({'verified_coordinate_samples':samples,'number_of_starting_sizes':len(widths),
        'minimum_number_of_distinct_drops_by_amplitude':shell_counts,
        'derivation':'For each m, take the largest certified number of marks with width at most m squared, then use disjoint dyadic orbits.'},indent=2))


if __name__ == '__main__':
    main()
