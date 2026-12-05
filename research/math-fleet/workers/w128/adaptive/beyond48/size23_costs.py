"""Record independently replayable suffix costs for the 23-point half patterns."""
from collections import Counter
import gzip, json, time
from pathlib import Path
from exception_cost import find
from half_search import Halves
ROOT=Path(__file__).resolve().parent
if __name__=='__main__':
    s=Halves(0,0);masks=list(map(int,(ROOT/'size23-masks.txt').read_text().split()))
    output=ROOT/'size23-costs.jsonl.gz';counts=Counter()
    with gzip.open(output,'wt',encoding='utf8',compresslevel=3) as f:
        for j,m in enumerate(masks):
            cert=find(m,s);counts[cert['suffix_cap']]+=1
            f.write(json.dumps(cert,separators=(',',':'))+'\n')
            if j%100==99:f.flush();print(j+1,dict(sorted(counts.items())),flush=True)
    print('complete',len(masks),dict(sorted(counts.items())),flush=True)
