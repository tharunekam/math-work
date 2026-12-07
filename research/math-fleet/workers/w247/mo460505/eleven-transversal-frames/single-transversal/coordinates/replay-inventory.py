from pathlib import Path
import json
import hashlib
p=Path(__file__).parent
rows=[json.loads(l) for l in (p/'all-565-native.jsonl').read_text().splitlines()]
assert sorted(r['index'] for r in rows)==list(range(565))
assert all('blocks' not in r and r['layers'][6]==0 for r in rows)
totals=[sum(r['layers'][i] for r in rows) for i in range(7)]
assert totals==[0,1130,72052,17984961,538987,10,0]
assert sum(r['nodes'] for r in rows)==2871899945
five=[json.loads(l) for l in (p/'five-frontier.jsonl').read_text().splitlines()]
assert len(five)==10 and all(sum(x['index']==r['index'] for x in five)==r['layers'][5] for r in rows)
print(json.dumps({'matrices':len(rows),'nodes':sum(r['nodes'] for r in rows),'layers':totals,'record_sha256':hashlib.sha256((p/'all-565-native.jsonl').read_bytes()).hexdigest()}))
