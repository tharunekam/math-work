"""Independently recover all selected middle cells from the block-series formula."""
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import json,time

from crossing_block_series import centered_table, target_slots, Requirements, verify_complete_distributions

HERE=Path(__file__).resolve().parent
INPUT=HERE.parent/'verifier/bin-certificates/middle-signed-exact-queries.json'
def digest(f):
    return sha256(f.read_bytes()).hexdigest()
if __name__=='__main__':
    start=time.perf_counter()
    controls=verify_complete_distributions(18,18)
    rows=json.loads(INPUT.read_bytes())['rows']
    expected={(m,l):int(bad) for m,l,bad,_ in rows}
    L=max(l for m,l in expected)
    M=max(m for m,l in expected)
    total=Counter()
    active=0
    sample=[]
    widths=Counter()
    for d in range(2,L+2):
        for a in range(1,min(d-1,M)+1):
            if gcd(a,d)!=1:
                continue
            slots=target_slots(a,d,expected)
            needed=Requirements(slot for ss in slots.values() for slot in ss)
            if not needed:
                continue
            active+=1
            now=time.perf_counter()
            counts=centered_table(a,d,needed,L)
            dt=time.perf_counter()-now
            if len(sample)<8 or d%31==0 and a==d//2:
                sample.append([a,d,len(needed),round(dt,5)])
            widths[max(r for p,n,r in needed)]+=1
            for cell,ss in slots.items():
                total[cell]+=sum(counts[t] for t in ss)
        if d%20==0:
            print('through denominator',d,'active',active,'elapsed',round(time.perf_counter()-start,2),flush=True)
    failures=[[m,l,str(bad),str(total[m,l])] for (m,l),bad in expected.items() if total[m,l]!=bad]
    assert not failures,failures[:12]
    report={'scope':'Independent exact integer audit of finite reset-block series. Pinned Lean numeric replay separately required.',
            'source_sha256':digest(HERE/'crossing_block_series.py'),'driver_sha256':digest(Path(__file__)),
            'query_sha256':digest(INPUT),'full_histogram_controls':controls,'checked_rows':len(rows),'active_prices':active,
            'maximum_width':L,'maximum_budget':M,'max_slack_histogram':dict(sorted(widths.items())),
            'sample_price_python_seconds':sample,'elapsed_seconds':round(time.perf_counter()-start,3),
            'failures':failures}
    print(json.dumps(report,indent=2))
    (HERE/'crossing-block-series-audit.json').write_text(json.dumps(report,indent=2)+'\n')
