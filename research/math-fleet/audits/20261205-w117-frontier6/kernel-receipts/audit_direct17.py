"""Bind both concrete theorems and all eight objects in the independent compact kernel verification."""
from pathlib import Path
import hashlib,io,json,re,tarfile,zipfile
D=Path(__file__).resolve().parent;R=D.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
p=D/'direct17-47514065995.zip';raw=p.read_bytes();assert len(raw)==13058142 and sha(raw)=='feaeb0bfbffee583f6d826c216f564ead42f2c4d16478118032b8b51765c7479'
z=zipfile.ZipFile(io.BytesIO(raw));val=lambda n:z.read(n).decode().strip()
manifest=lambda n:{v:k for k,v in (l.split() for l in val(n).splitlines())}
sources=manifest('sources.sha256');objs=manifest('oleans.sha256');expected=manifest('expected-base-objects.sha256')
assert len(sources)==len(objs)==8 and len(expected)==3 and all(objs[n]==h for n,h in expected.items())
assert all(l.endswith(': OK') for l in val('base-readback.txt').splitlines())
b=z.read('kernel-bundle.tar.gz');assert sha(b)=='d3fa5d59ccec386cb1153267cf5d158078562313a7af5c8d787ed8572e8b2885'==val('bundle.sha256').split()[0]
seen={};total=0
with tarfile.open(fileobj=io.BytesIO(b),mode='r|gz') as tar:
 for m in tar:
  assert m.isfile() and '/' not in m.name and m.name not in seen
  obj=tar.extractfile(m).read();seen[m.name]=sha(obj);total+=len(obj)
assert set(seen)==set(val('bundle-manifest.txt').splitlines()) and all(seen[n]==h for n,h in (sources|objs).items())
names=[n.removesuffix('.lean') for n in sources];timings={}
for n in names:
 assert f'lean -j1 -o {n}.olean {n}.lean' in val('commands.txt').splitlines()
 timings[n]=val(n+'.time');assert timings[n].endswith('exit=0')
 assert not re.search(r'error:|warning:|sorryAx|native_decide',val(n+'.log'))
rec=json.loads(z.read('independent-original-replay.json'));assert rec['verified'] and rec['geometric_rows']==39442 and rec['leaves']==559 and rec['forks']==558
assert rec['numeric_lean_source_sha256']==sources['F6CompactCase.lean']=='57b2a566f402a2c61848e9bbda8505a573a6d66e34cf73af08ab69ca81046e88'
pure=val('F6CompactCase.log');closed=val('F6CanonicalAdapter.log');assert pure=="'Green17FastPropagation.F6.Compact.closed' depends on axioms: [propext, Quot.sound]"
assert closed=="'Green17Bridge.FrontierSix.direct_rTTTTT_from_minimal_guard' depends on axioms: [propext, Classical.choice, Quot.sound]"
assert val('source-commit.txt')=='5b4bc00eb600b884b7f4b2e70e22e8982f816fca'
assert val('formal-base.txt')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and val('mathlib-base.txt')=='0df444a360eaa60ab8c11dca51a86af692955474'
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in val('lean-version.txt')
result=dict(verified=True,run=47514065995,job=145655553917,head=val('source-commit.txt'),conclusion='success',artifact=15931748111,size=len(raw),archive_sha256=sha(raw),raw_zip_git=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),object_bundle_sha256=sha(b),bundle_bytes=len(b),unpacked_bytes=total,members=len(seen),base_matches=expected,formal=val('formal-base.txt'),mathlib=val('mathlib-base.txt'),lean=val('lean-version.txt'),source_sha256=sources,object_sha256=objs,independent_replay=rec,numeric_theorem=pure,canonical_theorem=closed,timings=timings)
(D/'direct17-47514065995.json').write_text(json.dumps(result,indent=2)+'\n')
with zipfile.ZipFile(D/'direct17-47514065995-logs.zip','w') as dest:
 for item in z.infolist():
  if item.filename!='kernel-bundle.tar.gz':dest.writestr(item,z.read(item.filename))
print(json.dumps({k:result[k] for k in ['raw_zip_git','unpacked_bytes','members','object_sha256','timings']},indent=2))
