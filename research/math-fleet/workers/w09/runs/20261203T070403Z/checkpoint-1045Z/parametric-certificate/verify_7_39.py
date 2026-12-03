"""Verify every paired-redistribution witness from dimension 7 to 39."""
import json
from pathlib import Path
from verify_grid import verify

folder=Path(__file__).resolve().parent
records=[]
for suffix in ('7-16','17-39'):
    records.extend(json.loads(s) for s in (folder/f'finite-{suffix}.jsonl').read_text().splitlines())
assert [r['n'] for r in records]==list(range(7,40))
assert all(row['passed'] for row in records)
edge_count=sum(verify(row['n'],row) for row in records)
print(f'Validated all {len(records)} dimensions 7 through 39 and {edge_count} positive integer edges.')
