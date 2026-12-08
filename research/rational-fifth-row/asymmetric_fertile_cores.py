"""Widen both independent denominator bounds on every tall core already supporting at least three rectangles."""
import argparse
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import hashlib
import json
from pathlib import Path
import subprocess
import time
from asymmetric_report import certificate

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--source',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--bin',type=Path,required=True)
p.add_argument('--q',type=int,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
while True:
    status=json.loads((a.source/'status.json').read_bytes()); records=[]
    for batch in status['batches']:
        name=batch['name'];q0=batch['denominator_limit'];core=a.out/(name+'.cores');raw=a.out/(name+'.raw');receipt=a.out/(name+'.json')
        if not receipt.exists():
            selected=[]
            for line in (a.source/(name+'.raw')).read_text().splitlines():
                vals=line.split()
                if vals[0]=='core' and int(vals[9])>=3:selected.append(tuple(map(int,vals[1:5])))
            core.write_text(''.join(' '.join(map(str,c))+'\n' for c in selected))
            start=time.monotonic();tot=Counter();done=[];proofs=[]
            with core.open('r') as fin,raw.open('w',buffering=1) as fo:
                proc=subprocess.Popen([a.bin.resolve(),str(a.q),str(q0)],stdin=fin,stdout=subprocess.PIPE,text=True)
                assert proc.stdout
                for line in proc.stdout:
                    fo.write(line);kind,*row=line.split();quartet=tuple(map(int,row[:4]))
                    if kind=='core':
                        done.append(quartet);v=list(map(int,row[4:]))
                        tot.update(row_labels=v[0],column_labels=v[1],sieve_survivors=v[2],edges=v[3],fresh_rectangles=v[4])
                        continue
                    aa,bb,cc,_=quartet;rev=int(row[4]);xs=list(map(F,row[5:]))
                    rr={F(0),F(cc*cc-aa*aa)};zz={F(aa*aa),F(bb*bb)}
                    if rev:rr,zz=zz,rr
                    assert any(x.denominator>1 for x in xs)
                    rr.update(xs[:3]);zz.update(xs[3:])
                    assert any(isqrt(x.denominator)>q0 for x in xs)
                    for r in rr:
                        for z in zz:
                            t=r+z
                            assert t>=0 and isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator
                    if kind=='witness':
                        proof=certificate(rr,zz);proofs.append(proof)
                        (a.out/'WITNESS.json').write_text(json.dumps(proof,indent=2)+'\n')
                        print('FIVE',json.dumps(proof),flush=True)
                if proc.wait():raise RuntimeError('native core')
            assert done==selected or proofs
            result=dict(parent=name,parent_raw_sha256=batch['raw_sha256'],minimum_base_rectangles=3,q_initial=q0,q_extended=a.q,
                 planned=len(selected),checked=len(done),seconds=time.monotonic()-start,counts=dict(tot),witnesses=proofs,
                 raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest())
            receipt.write_text(json.dumps(result,indent=2)+'\n')
        rec=json.loads(receipt.read_bytes());records.append(rec)
        if rec['witnesses']:break
    result=dict(campaign_complete=bool(status.get('completed')),batches=records)
    temp=a.out/'status.tmp';temp.write_text(json.dumps(result,indent=2)+'\n');temp.replace(a.out/'status.json')
    if any(v['witnesses'] for v in records) or status.get('completed'):break
    time.sleep(5)
