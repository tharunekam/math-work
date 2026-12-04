"""Validate disjoint coverage, clipped histograms and the framing of a reproducible witness stream."""
import argparse
import json
import re
from hashlib import sha256
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('directory',type=Path)
parser.add_argument('--family',default='common')
parser.add_argument('--primary',action='store_true')
args=parser.parse_args()
out=[]
accepted=0
chunks_seen=0
for name in 'ABCD':
    file=args.directory/(args.family+'-digest-'+name+'.jsonl')
    items=[json.loads(line) for line in file.read_text().splitlines()]
    rec=items[-1]
    chunks=[o for o in items if 'chunk' in o]
    candidates=[o for o in items if 'candidate' in o]
    nlo,nhi=rec['lo'],rec['hi'];m,r=rec['modulus'],rec['residue']
    cap=rec['clamp'];size=rec['witness_record_bytes']
    assert cap==3 and size==7 and m==1742262
    assert re.fullmatch('[0-9a-f]{64}',rec['witness_stream_sha256'])
    first=nlo+(r-nlo)%m;tot=(nhi-first)//m+1;last=first+(tot-1)*m
    assert (first,last,tot)==(rec['first_n'],rec['last_n'],rec['whole_progression_checked'])
    position=first;count=0;hst=[0]*(cap+1);fallback=0
    for i,c in enumerate(chunks,1):
        assert c['chunk']==i and c['first_n']==position
        n=c['records'];assert c['last_n']==position+(n-1)*m
        position+=n*m;count+=n
        assert c['witness_bytes']==n*size and re.fullmatch('[0-9a-f]{64}',c['witness_sha256'])
        assert sum(c['histogram'])==n
        hst=[a+b for a,b in zip(hst,c['histogram'])]
        fallback+=c['fallback']
    assert position==last+m and count==tot and hst==rec['histogram_clamped'] and fallback==rec['exact_full_fallback_count']
    assert sum(hst[:cap])==len(candidates)
    if args.primary:
        raw=args.directory/(args.family+'-family-'+name+'.jsonl')
        before=[json.loads(l) for l in raw.read_text().splitlines()]
        assert before[-1]=={k:v for k,v in rec.items() if k not in ['witness_record_bytes','witness_stream_sha256']}
        assert before[:-1]==candidates
    if out:assert out[-1]['hi']+1==nlo and out[-1]['last_n']+m==first
    out.append({'segment':name,'lo':nlo,'hi':nhi,'first_n':first,'last_n':last,'records':tot,
                'stream_bytes':size*tot,'stream_sha256':rec['witness_stream_sha256'],'chunks':len(chunks),
                'receipt_sha256':sha256(file.read_bytes()).hexdigest(),'histogram':hst})
    accepted+=tot;chunks_seen+=len(chunks)
print(json.dumps({'family':args.family,'residue':r,'modulus':m,'all_intervals_contiguous':True,
      'all_progression_members_checked':accepted,'witness_stream_bytes':7*accepted,'chunk_count':chunks_seen,
      'independent_primary_receipts_match':args.primary,'histogram':[sum(p['histogram'][j] for p in out) for j in range(4)],'segments':out},indent=2))
