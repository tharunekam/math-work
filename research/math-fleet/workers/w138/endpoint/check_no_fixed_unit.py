from functools import reduce
from operator import and_
from pathlib import Path
import json
from check_unit_masks import verify

root = Path(__file__).parent
for side in (0,15):
    names = [f'masks-{side}.jsonl', f'disjoint-{side}.jsonl', 'no-fixed-unit.jsonl']
    entries = [e for name in names for line in (root/name).read_text().splitlines()
               if (e := json.loads(line))['omitted'] == side]
    for e in entries:
        verify(e)
    for key in ('forced_true','forced_false'):
        assert reduce(and_,(int(e[key],16) for e in entries)) == 0
    print(f'Omitted {side}: no common forced unary sign across {len(entries)} checked orientations')
