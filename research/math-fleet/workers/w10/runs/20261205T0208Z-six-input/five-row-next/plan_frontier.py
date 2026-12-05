from pathlib import Path
import json
import sys

jobs=json.loads(Path(sys.argv[1]).read_text())
assert isinstance(jobs,list) and 1<=len(jobs)<=12
seen=set()
for job in jobs:
    assert set(job)=={'row','start','stop'} and all(type(v) is int for v in job.values())
    r=job['row'];s=job['start'];e=job['stop']
    assert 0<=r<12 and r not in seen and 1000000<s<=e<=5000000
    seen.add(r)
print(json.dumps({'include':jobs},separators=(',',':')))
