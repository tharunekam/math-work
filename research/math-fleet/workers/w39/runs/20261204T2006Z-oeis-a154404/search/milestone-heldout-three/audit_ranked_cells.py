"""Verify the 16 held-out progressions, their chunk witnesses and the one exceptional count."""
from collections import Counter
from hashlib import sha256
import json,re
from pathlib import Path
import sys
d=Path(sys.argv[1])
job=json.loads((d/'ranked-exact-cells.json').read_text())
basis=job['modulus'];prior={tuple(x) for x in job['excluded_two_prime_residues']}
classes=job['leaders'][:16]
assert len({x['r'] for x in classes})==16 and all(0<=x['r']<basis for x in classes)
all_hist=Counter();found=[];out=[]
for i,cell in enumerate(classes,1):
    p=d/('ranked-exact-'+str(i).zfill(2)+'.jsonl')
    rows=[json.loads(l) for l in p.read_text().splitlines()]
    run=rows[-1];m,r=run['modulus'],run['residue'];nlo,nhi=run['lo'],run['hi']
    assert (nlo,nhi,m,r)==(job['lo'],job['hi'],basis,cell['r'])
    assert (r%29,r%31) not in prior and r%1938==job['base_residue']
    assert (r%23,r%29,r%31)==(cell['r23'],cell['r29'],cell['r31'])
    n0=nlo+(r-nlo)%m;size=1+(nhi-n0)//m;last=n0+(size-1)*m
    assert (n0,last,size)==(run['first_n'],run['last_n'],run['whole_progression_checked'])
    assert run['clamp']==4 and run['witness_record_bytes']==9
    assert re.fullmatch('[0-9a-f]{64}',run['witness_stream_sha256'])
    cursor=n0;hist=Counter();ns=[];chunks=0
    for event in rows[:-1]:
        if 'candidate' in event:
            ns.append([event['candidate'],event['exact_distinct_prime_shifts']])
            assert ns[-1][0]%m==r and nlo<=ns[-1][0]<=nhi
            continue
        chunks+=1
        assert event['chunk']==chunks and event['first_n']==cursor
        k=event['records'];cursor+=k*m
        assert event['last_n']==cursor-m and event['witness_bytes']==9*k
        assert re.fullmatch('[0-9a-f]{64}',event['witness_sha256'])
        assert sum(event['histogram'])==k
        hist.update({j:v for j,v in enumerate(event['histogram'])})
    assert cursor==last+m and [hist[j] for j in range(5)]==run['histogram_clamped']
    assert sum(hist[j] for j in range(4))==len(ns) and sum(hist.values())==size
    all_hist.update(hist);found+=ns
    out.append({'selection':i,'rank_among_all_20677':cell['rank'],'residue':r,'records':size,
                'chunks':chunks,'witness_stream_sha256':run['witness_stream_sha256'],'receipt_sha256':sha256(p.read_bytes()).hexdigest()})
assert found==[[436077899932483,3]]
print(json.dumps({'held_out_from_prior_three_whole_AP_families':True,'distinct_selected_classes':len(classes),'total_distinct_integers':sum(all_hist.values()),'clipped_histogram':list(all_hist[j] for j in range(5)),'exceptions':found,'cells':out},indent=2))
