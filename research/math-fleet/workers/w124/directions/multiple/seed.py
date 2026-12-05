from itertools import combinations
from pathlib import Path
import hashlib,re
p=Path(__file__).resolve().parent
raw=(p.parent/'gluing/rooted-input.des').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='3c3878855f3715d60b2cc58bc3adf8585ac5015550c312f82fbfe93457541ea2'
lines=[]
for part in re.findall(r'blocks := (.*?)isBinary',raw.decode(),re.S):
    blocks=[set(map(int,t)) for t in re.findall(r'\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]',part)]
    for root in range(1,14):
        pairs=sorted(tuple(sorted(t-{root})) for t in blocks if root in t)
        label={v:2*i+s for i,pair in enumerate(pairs) for s,v in enumerate(pair)}
        rows=[sorted(label[x] for x in t) for t in blocks if root not in t]
        assert len(rows)==20
        lines.extend(' '.join(map(str,l)) for l in sorted(rows))
(p/'rooted-models.txt').write_text('\n'.join(lines)+'\n')
