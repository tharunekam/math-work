"""Project each shifted-transposition target not already classified in the previous ledgers."""
import json
from pathlib import Path
from collections import defaultdict
import fast_project
import w10_follow

w10_follow.records = fast_project.fast_records
files = ['rational-transpose-rows512.jsonl','zero-transpose-rows1024.jsonl',
         'rational-transpose-fractions56.jsonl','zero-transpose-fractions56.jsonl']
targets = defaultdict(set)
for filename in files:
    path = Path(filename)
    if not path.exists():
        continue
    for line in path.open():
        if not line.endswith('\n'):
            continue
        for abc,hits,origin in json.loads(line)[3]:
            if origin != [0,1]:
                targets[tuple(abc)].update(hits)
dest = Path('shifted-transpose-projections.jsonl')
existing = set(tuple(json.loads(line)[0]) for line in dest.open()) if dest.exists() else set()
with dest.open('a',buffering=1) as out:
    for abc,hits in sorted(targets.items()):
        if abc in existing:
            continue
        result = w10_follow.search(abc,10**700,30000)
        if result['status'] == 'completed':
            marks = [x for x,y in result['marks']]
            assert hits <= set(marks)
            print(json.dumps([abc,result['norms'],marks],separators=(',',':')),file=out)
