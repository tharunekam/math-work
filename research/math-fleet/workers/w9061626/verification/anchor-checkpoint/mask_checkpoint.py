"""Pack only source modules that have a matching completed compiler and kernel receipt."""
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile

root=Path(__file__).resolve().parent
queue=root.parent/'partition-prime/native-queue'
allfiles={}
modules={}
for pf in sorted(queue.glob('*.json')):
    try:d=json.loads(pf.read_bytes())
    except ValueError:continue
    if not isinstance(d,dict):continue
    for m in d.get('modules',[]):
        name=m['name']
        if name not in {'Owner36Anchor','Owner36NatRangeChain','Owner36MaskExample','Owner36CofactorSound','Owner36CofactorPhase','Owner36ProperSubtree','Owner36CofactorBridgeHarness','Owner36CofactorRows'}:continue
        path=root/(name+'.lean')
        if not path.is_file():path=root.parent/'partition-prime'/(name+'.lean')
        if not path.is_file():continue
        raw=path.read_bytes()
        if m['compile']['exit']!=0 or m.get('checker',{}).get('exit')!=0 or hashlib.sha256(raw).hexdigest()!=m['source_sha256']:continue
        allfiles['sources/'+name+'.lean']=raw
        allfiles['receipts/'+pf.name]=pf.read_bytes()
        modules[name]=dict(source_sha256=m['source_sha256'],object_sha256=m['object_sha256'],receipt=pf.name)
for f in ['inherited-codes.tsv.gz','inherited-costs.jsonl','inherited-independent.json','cheapest_inherited.cpp.inc','replay_inherited.py','full-mask-tables.tsv.gz','full-mask-replay.json','replay_normalized_seed.py','normalized-mask-budget.json','mask-sample.json']:
    allfiles['data/'+f]=(root/f).read_bytes()
allfiles['manifest.json']=(json.dumps(dict(registered_step='oeis-a325480.R1.H3.R2.H3.R1.H2',role='checked auxiliary proofs and independently replayed numerical inputs',modules=modules),indent=2)+'\n').encode()
dest=root/'certified-anchor-checkpoint.tar.gz'
mem=io.BytesIO()
with tarfile.open(fileobj=mem,mode='w',format=tarfile.USTAR_FORMAT)as tar:
    for f,data in sorted(allfiles.items()):
        i=tarfile.TarInfo(f);i.size=len(data);i.mode=0o644;i.mtime=0;tar.addfile(i,io.BytesIO(data))
dest.write_bytes(gzip.compress(mem.getvalue(),mtime=0))
with tarfile.open(dest) as t:assert {m.name:t.extractfile(m).read() for m in t.getmembers()}==allfiles
print(sorted(modules),dest.stat().st_size,hashlib.sha256(dest.read_bytes()).hexdigest())
