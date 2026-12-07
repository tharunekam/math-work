from collections import defaultdict
import json
from pathlib import Path
import re
import sys

source = Path(sys.argv[1])
pat = re.compile(r'height 8782 (\d+) (\d+) (\d+) (\d+) unsignedJ=(\d+) withRoots=(\d+) oddZ=(\d+) exact=(\d+) squares=(\d+) witnesses=(\d+)')
bands = defaultdict(list)
for file in sorted(source.glob('[0-9]*.txt')):
    lines = file.read_text().splitlines()
    if len(lines) != 1:
        raise ValueError(f'unexpected witness or output in {file}')
    row = pat.fullmatch(lines[0])
    if not row:
        raise ValueError(str(file))
    lo, hi, a, b, *counts = map(int, row.groups())
    assert file.stem == f'{a}_{b}_{lo}_{hi}' and counts[0] == hi-lo+1 and counts[-1] == 0
    bands[a,b].append((lo,hi,counts))
report = []
for a,b in [(5000001,1000000000),(1000000001,4000000000),(4000000001,16000000000),(16000000001,32000000000)]:
    rows = sorted(bands[a,b])
    cursor = 1
    for lo,hi,_ in rows:
        assert lo == cursor, (a, b, cursor, lo)
        cursor = hi+1
    assert cursor-1 == 2063*b//20000, (a, b, cursor)
    report.append(dict(minimum_height=a, maximum_height=b, last_pair_sum_parameter=cursor-1, shards=len(rows), unsigned_parameters=sum(x[2][0] for x in rows), cubic_roots_retained=sum(x[2][1] for x in rows), odd_z_candidates=sum(x[2][2] for x in rows), exact=sum(x[2][3] for x in rows), squares=sum(x[2][4] for x in rows), witnesses=0))
print(json.dumps(report,indent=2))
