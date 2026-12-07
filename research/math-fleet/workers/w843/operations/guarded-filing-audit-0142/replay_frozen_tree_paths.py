"""Inspect hash-verified Git directory trees of the frozen all-author roster, reduced to exact family paths."""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from zipfile import ZipFile
import gzip, json, os, shutil, sys, tempfile, time

base=Path(__file__).resolve().parent
pins=json.loads((base/'physical-window-pins.json').read_bytes())
source=base/'erdos601-upstream.py'
spec=spec_from_file_location('w840',source); reader=module_from_spec(spec);spec.loader.exec_module(reader)
reader.TARGET=pins['prefix']
prior=base/'physical-prior'
objects=lambda p:json.loads(gzip.decompress(p.read_bytes()))
commits=objects(prior/'commits.json.gz')
roots=objects(prior/'roots.json.gz')
with ZipFile(prior/(str(pins['roster']['id'])+'.zip')) as z:
    rs=gzip.decompress(z.read('roster.jsonl.gz'))
assert sha256(rs).hexdigest()==pins['prior_roster_sha256']
roster=[json.loads(line) for line in rs.splitlines()]
out=base/'physical-roster'
out.mkdir(exist_ok=True)
tempfile.tempdir=str(out)
reader.OUT=out
target=json.loads((base/'recent-physical/finite-current-targets.json').read_bytes())['prime_gap']['exact']
known=objects(base/'physical-named/directories.json.gz')
start=time.monotonic()
for kind in sys.argv[1:] or ['reductions','proofs']:
    assert kind in {'reductions','proofs'}
    dest=out/kind
    dest.mkdir(exist_ok=True)
    seen=set()
    non_directory=[]
    for row in sorted(roster,key=lambda r:r['number'],reverse=True):
        entry=roots[commits[row['headRefOid']]].get(kind)
        if entry:
            mode,oid=entry
            if mode!='40000':
                non_directory.append([row['number'],row['headRefOid'],mode,oid])
                continue
            seen.add(oid)
    (dest/'non-directory.json').write_text(json.dumps(non_directory,indent=2)+'\n')
    ordered=sorted(seen)
    hits={}
    saved=0
    for i in range(0,len(ordered),48):
        ids=ordered[i:i+48]
        path=dest/(str(i)+'.json.gz')
        if path.exists():
            found=objects(path)
        else:
            found={oid:known[oid] for oid in ids if oid in known}
            missing=set(ids)-found.keys()
            while shutil.disk_usage(out).free < 16*1024**2:
                time.sleep(30)
            if missing:
                res,omitted=reader.scan('directories',missing,len(missing))
                if omitted: raise ValueError(('incomplete enumeration',i,omitted))
                found.update(res)
            assert set(found)==set(ids)
            p=path.with_suffix('.tmp')
            p.write_bytes(gzip.compress(json.dumps(found,separators=(',',':')).encode(),mtime=0))
            os.replace(p,path)
        assert set(found)==set(ids)
        saved+=len(found)
        for oid, entries in found.items():
            for name,mode,blob in entries:
                if kind+'/'+name in target or name==pins['prefix']+'.disproof.lean':
                    hits.setdefault(oid,[]).append([name,mode,blob])
        if i%480==0 or saved==len(ordered):
            report={'started':start,'captured_at':datetime.now(timezone.utc).isoformat(),
                'roster_sha256':pins['prior_roster_sha256'],'reader_sha256':sha256(source.read_bytes()).hexdigest(),
                'target_prefix':reader.TARGET,'kind':kind,'count':saved,'total':len(ordered),
                'verified_all':saved==len(ordered),'matches':hits,'examined_ordinal':i,
                'elapsed_s':round(time.monotonic()-start,2)}
            (dest/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
            print('W843 exact path coverage',kind,saved,len(ordered),len(hits),flush=True)
