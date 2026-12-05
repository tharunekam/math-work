"""Check every expected class and independently recount its slowest candidates."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import sys
from sympy import isprime
from fit import shifts_at


def summarize(root,heights):
    compiled=[]
    totals=0
    for H in heights:
        for p in (0,1):
            f=root/f'{H}-{p}.json';d=json.loads(f.read_text())
            M=d['modulus'];L=d['lower'];shifts=shifts_at(H,p)
            trace=sha256();digest=sha256();total=0;audits=0;min_item=None
            for ix,fit in enumerate(d['classes']):
                raw=(root/'receipts'/f'{H}-{p}-{ix}.json').read_bytes();row=json.loads(raw)
                assert row['exit_code']==0 and not row['near_misses']
                r=fit['residue'];count=(H-r)//M-(L-1-r)//M
                assert row['summary'][:8]==[p,L,H,M,1,count,4,0] and row['residue']==r
                trace.update(raw)
                digest.update((str(row['summary'][-1])+'\n').encode())
                total+=count
                candidates=row['audited_risk_examples']
                assert len(candidates)==min(count,32)
                pick=min((v[2],v[0]) for v in candidates)
                m,n=pick
                assert n%M==r
                independently=sum(isprime(n-x) for x in shifts if x<=n-3)
                assert independently==m
                if min_item is None or pick<min_item:min_item=pick
                audits+=1
            compiled.append(dict(height=H,lower=L,upper=H,parity=p,modulus=M,classes=len(d['classes']),
                exact_distinct_inputs=total,certified_witnesses_per_input_at_least=4,
                inputs_below_four=0,input_manifest_sha256=sha256(f.read_bytes()).hexdigest(),
                ordered_class_receipts_sha256=trace.hexdigest(),ordered_witness_fingerprints_sha256=digest.hexdigest(),
                sympy_recounted_inputs=audits,smallest_fully_counted_risk_example=dict(
                    n=min_item[1],prime_residuals=min_item[0])))
            totals+=total
    return dict(scope='Exact sweep for the specified fitted CRT classes and height intervals. The recorded fully counted example is a sampled record, not a minimum over all scanned inputs.',
        inputs_git_archive='3a3208ec213adb1bc84ca3ff00466bc9cec46928',
        initialization_receipt='6fe1fb94ebf3073390179873735c79b9ddb67aa5',
        total_distinct_inputs=totals,windows=compiled)

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    print(json.dumps(summarize(root,[int(h) for h in sys.argv[1:]]),indent=2))
