"""Run reproducible disjoint asymmetric-core batches with per-batch checking and resumable receipts."""
import argparse
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path
from asymmetric_plan import cores
from asymmetric_report import certificate

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--work',type=Path,required=True)
p.add_argument('--bin',type=Path,required=True)
p.add_argument('--known',type=Path,nargs='+',required=True)
p.add_argument('--batch',type=int,default=512)
p.add_argument('--bands',nargs='+',required=True,help='low:high:qmax, low exclusive and high inclusive')
opt=p.parse_args();here=Path(__file__).resolve().parent
opt.work.mkdir(parents=True,exist_ok=True);known=list(opt.known)
bands=[list(map(int,a.split(':'))) for a in opt.bands]
assert all(len(b)==3 and b[0]<b[1] and b[2]>0 for b in bands)
assert all(a[1]<=b[0] for a,b in zip(bands,bands[1:]))
all_cores,n=cores(max(b[1] for b in bands))
batches=[];evidence=dict(primitive_quartets_through_maximum=n,maximum=bands[-1][1],bands=bands,
                         baseline=[dict(name=f.name,sha256=hashlib.sha256(f.read_bytes()).hexdigest()) for f in known],batches=batches)
def write_status():
    temp=opt.work/'status.json.tmp';temp.write_text(json.dumps(evidence,indent=2)+'\n');temp.replace(opt.work/'status.json')
for lo,hi,q in bands:
    selected=[v for v in all_cores if lo<v[3]<=hi]
    for step in range(0,len(selected),opt.batch):
        batch=selected[step:step+opt.batch];name=f'core-{lo+1:03d}-{hi:03d}-q{q:03d}-{step//opt.batch:03d}'
        prefix=opt.work/name
        plan=prefix.with_suffix('.cores');raw=prefix.with_suffix('.raw');receipt=prefix.with_suffix('.json');seeds=prefix.with_suffix('.seeds.json')
        plan.write_text(''.join(' '.join(map(str,r))+'\n' for r in batch))
        if not receipt.exists():
            start=time.monotonic()
            with plan.open('r') as inp, raw.open('w',buffering=1) as out:
                proc=subprocess.Popen([opt.bin.resolve(),str(q)],stdin=inp,stdout=subprocess.PIPE,text=True)
                assert proc.stdout is not None
                for line in proc.stdout:
                    out.write(line)
                    if line.startswith('witness '):
                        fields=line.split();a,b,c,d,rev=map(int,fields[1:6]);extra=list(map(F,fields[6:]))
                        rows=[F(0),F(c*c-a*a)];cols=[F(a*a),F(b*b)]
                        if rev:rows,cols=cols,rows
                        proof=certificate([*rows,*extra[:3]],[*cols,*extra[3:]])
                        (opt.work/'WITNESS.json').write_text(json.dumps(proof,indent=2)+'\n')
                        print('FIVE',json.dumps(proof),flush=True)
                if proc.wait():raise RuntimeError(name+' native')
            elapsed=time.monotonic()-start
            subprocess.run([sys.executable,str(here/'asymmetric_report.py'),'--raw',str(raw),'--plan',str(plan),
                            '--q',str(q),'--elapsed',str(elapsed),'--new-seeds',str(seeds),'--receipt',str(receipt),
                            '--known',*map(str,known)],check=True,stdout=subprocess.DEVNULL)
        r=json.loads(receipt.read_bytes())
        assert r['core_plan_sha256']==hashlib.sha256(plan.read_bytes()).hexdigest()
        assert r['raw_sha256']==hashlib.sha256(raw.read_bytes()).hexdigest() and r['denominator_limit']==q
        assert r['new_seeds_sha256']==hashlib.sha256(seeds.read_bytes()).hexdigest()
        batches.append({k:v for k,v in r.items() if k not in ['rectangles','witnesses']}|dict(name=name,witnesses=len(r['witnesses'])))
        write_status()
        print(name,r['completed'],r['additional_shapes'],r['totals']['edges'],f"{r['elapsed_seconds']:.3f}",flush=True)
        if r['witnesses']:
            (opt.work/'WITNESS.json').write_text(json.dumps(r['witnesses'],indent=2)+'\n')
            print('FIVE',json.dumps(r['witnesses']),flush=True);sys.exit(0)
        known.append(seeds)
evidence['completed']=True;write_status()
