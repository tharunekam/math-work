"""Archive only height bands with every planned core and every direct-extension chart verified."""
import argparse
import gzip
import hashlib
import io
import json
import tarfile
from pathlib import Path
from asymmetric_plan import cores

p=argparse.ArgumentParser(description=__doc__)
for n in ['campaign','extensions','merged','out']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--through',type=int,required=True)
p.add_argument('--after',type=int,default=0)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
status=json.loads((a.campaign/'status.json').read_bytes());reg=json.loads((a.merged/'registry.json').read_bytes())
assert not reg['witnesses']
plan,_=cores(status['maximum'])
summaries=[]
for lo,hi,q in status['bands']:
    if hi>a.through or hi<=a.after:continue
    prefix=f'core-{lo+1:03d}-{hi:03d}-q{q:03d}'
    parts=[b for b in status['batches'] if b['name'].startswith(prefix+'-')]
    merged=next(b for b in reg['bands'] if b['name']==prefix)
    expected=sum(lo<row[-1]<=hi for row in plan)
    assert expected==sum(b['completed'] for b in parts)==merged['checked_cores']
    assert len(parts)==merged['direct_checked_batches']==merged['checked_chart_batches']
    assert merged['direct_full_hits']==0
    seed=a.merged/(prefix+'.seeds.json');data=seed.read_bytes()
    assert hashlib.sha256(data).hexdigest()==merged['merged_seed_sha256']
    (a.out/(prefix+'.seeds.json.gz')).write_bytes(gzip.compress(data,mtime=0))
    mem=io.BytesIO(); files=[]
    for b in parts:
        assert not b['witnesses']
        for ext in ['.cores','.raw','.json','.seeds.json']:
            f=a.campaign/(b['name']+ext);files.append(('core/'+f.name,f.read_bytes()))
        for ext in ['.raw','.receipt.json']:
            f=a.extensions/(b['name']+ext)
            if ext=='.raw' and not f.exists():continue
            files.append(('fifth/'+f.name,f.read_bytes()))
    stage=dict(lower_core_root_exclusive=lo,upper_core_root_inclusive=hi,independent_graph_denominator=q,**merged)
    files.append(('stage.json',(json.dumps(stage,indent=2)+'\n').encode()))
    with tarfile.open(fileobj=mem,mode='w') as tar:
        for name,buf in sorted(files):
            inf=tarfile.TarInfo(name);inf.size=len(buf);inf.mode=0o644;inf.mtime=0;tar.addfile(inf,io.BytesIO(buf))
    out=a.out/(prefix+'.evidence.tar.gz');out.write_bytes(gzip.compress(mem.getvalue(),mtime=0))
    summaries.append(dict(**stage,evidence_sha256=hashlib.sha256(out.read_bytes()).hexdigest()))
(a.out/f'run-through-{a.through}.json').write_text(json.dumps(dict(previous_height=a.after,through=a.through,
             initial_registry=reg['initial_classes'],bands=summaries),indent=2)+'\n')
print([(b['name'],b['checked_cores'],b['new_shapes'],b['direct_chart_candidate_pairs']) for b in summaries])
