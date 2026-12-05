"""Bound the number of sampled rows hit by any one certified short-rank prime."""
from collections import Counter
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'selected-factors'))
from fixed_checks import compressed_column, pairs
payload=json.loads((here/'candidates.json').read_text())
result=[]
for parity in (0,1):
    sample=pairs(parity,16384); bounds=[]
    for candidate in payload['candidates']:
        q=candidate['prime']
        T,ids=compressed_column(q,sample,payload['g'])
        assert T==candidate['period']
        bounds.append([q,max(Counter(ids).values())])
    result.append({'parity':parity,'max':max(c for _,c in bounds),'prime_peaks':bounds})
print(json.dumps(result,indent=2))
