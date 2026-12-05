"""Source and object audit for the official two strengthened CNF exclusions from hosted run 47517496483."""
from pathlib import Path
import hashlib,io,json,re,tarfile,zipfile
D=Path(__file__).resolve().parent; A=D/'strengthened-47517496483.zip'
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=A.read_bytes()
assert len(raw)==7124920 and sha(raw)=='9bf24db99e3e178f3ca08b90ddeb9cc77a921533ba023f3dc136f9ec5ea72c81'
z=zipfile.ZipFile(io.BytesIO(raw))
v=lambda n:z.read(n).decode().strip()
def hashes(n):
 return {k:h for h,k in (l.split() for l in v(n).splitlines())}
src=hashes('sources.sha256');obj=hashes('oleans.sha256');base=hashes('expected-base-objects.sha256')
assert len(base)==3 and all(obj[k]==h for k,h in base.items())
assert all(l.endswith(': OK') for l in (v('base-readback.txt')+'\n'+v('input-readback.txt')).splitlines())
assert v('source-commit.txt')=='c044992628cb9b0408aaa5f5163aa7300f109ede'
assert v('formal-base.txt')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert v('mathlib-base.txt')=='0df444a360eaa60ab8c11dca51a86af692955474'
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in v('lean-version.txt')
bundle=z.read('kernel-bundle.tar.gz');bundle_sha=sha(bundle);assert bundle_sha==v('bundle.sha256').split()[0]
seen={};uncompressed=0
with tarfile.open(fileobj=io.BytesIO(bundle),mode='r|gz') as f:
 for m in f:
  assert m.isfile() and '/' not in m.name and m.name not in seen
  data=f.extractfile(m).read();seen[m.name]=sha(data);uncompressed+=len(data)
assert seen==src|obj and set(v('bundle-manifest.txt').splitlines())==set(seen)
facts=[json.loads(x) for x in v('all-original-rows.jsonl').splitlines()]
assert [f['rows'] for f in facts]==[82251,217782] and [f['leaves'] for f in facts]==[1152,3428]
for f in facts:assert f['verified'] and f['formula_sha256']=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
parts=json.loads(v('factored-sources.json'))
for i,s in enumerate(parts):
 assert s['original']==facts[i]['source_sha256'] and s['theorems']==facts[i]['groups']
 assert all(src[k+'.lean']==h for k,h in s['module_sha256'].items())
mods=v('modules.txt').splitlines()
assert set(mods)=={Path(k).stem for k in obj} and len(mods)==len(set(mods))
times={}
for m in mods:
 log=v(m+'.log')
 assert all(x not in log for x in ['error:','warning:','sorryAx','native_decide'])
 if m+'.time' in z.namelist():
  match=re.fullmatch(r'seconds=([.0-9]+) max_rss_kb=(\d+) exit=0',v(m+'.time'));assert match
  times[m]={'seconds':float(match[1]),'max_rss_kib':int(match[2])}
for m in ['F6Strength16','F6Strength15','F6StrongOriginal']:
 for line in v(m+'.log').splitlines():
  assert re.fullmatch(r"'.+' depends on axioms: \[propext, Classical.choice, Quot.sound\]",line)
assert 'direct_rTTTTT_from_16' in v('F6StrongOriginal.log') and 'direct_rFTTTT_from_15' in v('F6StrongOriginal.log')
assert len(times)==len(mods)-3
report=dict(run=47517496483,job=145666189419,head=v('source-commit.txt'),conclusion='success',artifact=15935087736,archive_bytes=len(raw),archive_sha256=sha(raw),bundle_sha256=bundle_sha,bundle_bytes=len(bundle),unpacked_bytes=uncompressed,object_count=len(obj),compiled_object_count=len(times),pinned_dependencies=base,formal=v('formal-base.txt'),mathlib=v('mathlib-base.txt'),lean=v('lean-version.txt'),checked_cubes=facts,source_sha256=src,object_sha256=obj,commands=v('commands.txt').splitlines(),canonical_theorems=v('F6StrongOriginal.log').splitlines(),canonical_time=times['F6StrongOriginal'],kernel_seconds=sum(t['seconds'] for t in times.values()),max_rss_kib=max(t['max_rss_kib'] for t in times.values()))
out=D/'strengthened-47517496483.json';out.write_text(json.dumps(report,indent=2)+'\n')
dest=D/'strengthened-47517496483-parts';dest.mkdir(exist_ok=True)
parts=[]
for i,start in enumerate(range(0,len(raw),1450000)):
 b=raw[start:start+1450000];p=dest/('archive.part%02d'%i);p.write_bytes(b);parts.append(dict(path=p.name,bytes=len(b),sha256=sha(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()))
assert b''.join((dest/r['path']).read_bytes() for r in parts)==raw
(dest/'manifest.json').write_text(json.dumps(dict(artifact=15935087736,run=47517496483,bytes=len(raw),sha256=sha(raw),parts=parts),indent=2)+'\n')
print({k:report[k] for k in ['canonical_time','max_rss_kib','kernel_seconds','object_count','compiled_object_count','bundle_sha256']})
