"""Independently verify the raw output, target, cap, and exact coverage of ten completed bands."""
import hashlib
import json
from pathlib import Path
root = Path(__file__).resolve().parent
H = 256_000_000_000
N = 24 * 8782
summary = []
for stop in range(22_000_000_000, 40_000_000_001, 2_000_000_000):
    start = stop - 1_999_999_999
    cap = (stop**3 + N) // (6 * H * (H - 3*stop//2))
    path = root / f"{start}_{stop}_1_{cap}.jsonl"
    next_pair = 1
    counts = dict(squares=0, exact=0, oddZ=0, withRoots=0, witnesses=0)
    rows = 0
    for line in path.read_text().splitlines():
        row = json.loads(line)
        out = row['stdout']
        assert hashlib.sha256(out.encode()).hexdigest() == row['sha256']
        assert row['exit'] == 0 and row['argv'][1:6] == ['--total','8782',str(start),str(stop),str(H)]
        lo, hi = map(int, row['argv'][6:])
        assert lo == next_pair <= hi <= cap
        fields = out.split()
        assert fields[:6] == ['total', '8782', str(lo), str(hi), str(start), str(stop)]
        facts = {k:int(v) for k,v in (w.split('=') for w in fields[6:])}
        assert facts['excludedHeight'] == H and facts['unsignedJ'] == hi-lo+1 and facts['witnesses'] == 0
        for key in counts:
            counts[key] += facts[key]
        next_pair = hi+1
        rows += 1
    assert next_pair == cap+1
    summary.append(dict(start=start,stop=stop,pairCap=cap,shards=rows,**counts))
print(json.dumps(dict(heightPrerequisite=H,bands=summary,
    totalShards=sum(r['shards'] for r in summary),totalPairIndices=sum(r['pairCap'] for r in summary),
    totalSquareTests=sum(r['squares'] for r in summary),witnesses=sum(r['witnesses'] for r in summary)),indent=2))
