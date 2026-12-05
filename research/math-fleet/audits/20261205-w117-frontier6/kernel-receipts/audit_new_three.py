"""Source and object audit for the official three subsequent exact CNF exclusions from hosted run 47522564387."""
from pathlib import Path
import hashlib,io,json,re,tarfile,zipfile
D=Path(__file__).resolve().parent; A=D/'stronger-47522564387.zip'
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=A.read_bytes()
assert len(raw)==13457638 and sha(raw)=='5db2f0540f08c204873e0f60dd98c4c9f1fef94624a8e0de0882d8942c234bd3'
z=zipfile.ZipFile(io.BytesIO(raw))
v=lambda n:z.read(n).decode().strip()
def hashes(n):
 return {k:h for h,k in (l.split() for l in v(n).splitlines())}
src=hashes('sources.sha256');obj=hashes('oleans.sha256');base=hashes('expected-base-objects.sha256')
assert len(base)==3 and all(obj[k]==h for k,h in base.items())
assert all(l.endswith(': OK') for l in (v('base-readback.txt')+'\n'+v('input-readback.txt')).splitlines())
assert v('source-commit.txt')=='a852ec636ed4519164432390e74b391541795c6b'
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
import ast
parts=json.loads(v('factored-sources.json'))
facts=[]
for i,line in enumerate(v('original-rows.txt').splitlines()):
 body,tree=line.removeprefix('compact ').split(' exact original topology ')
 r=ast.literal_eval(body);m=parts[i]
 assert r['original_rows']==m['geometry_rows'] and r['source_contradictions']==m['original_conflicts'] and r['forks']==m['original_forks']
 assert r['literal_contradictions']==0 and tree==m['original_postfix_sha256'] and all(src[k+'.lean']==h for k,h in m['hashes'].items())
 facts.append(dict(**r,tree=tree,groups=m['groups'],numerals_sha256=m['original_sha256']))
assert [f['source_contradictions'] for f in facts]==[3506,2642,1685] and [f['original_rows'] for f in facts]==[56011,42536,25937]
mods=v('modules.txt').splitlines()
assert set(mods)=={Path(k).stem for k in obj} and len(mods)==len(set(mods))
times={}
for m in mods:
 log=v(m+'.log')
 assert all(x not in log for x in ['error:','warning:','sorryAx','native_decide'])
 if m+'.time' in z.namelist():
  match=re.fullmatch(r'seconds=([.0-9]+) max_rss_kb=(\d+) exit=0',v(m+'.time'));assert match
  times[m]={'seconds':float(match[1]),'max_rss_kib':int(match[2])}
for m in ['F6Shared14','F6Shared15','F6Shared28','F6NewOriginalThree']:
 for line in v(m+'.log').splitlines():
  assert re.fullmatch(r"'.+' depends on axioms: \[propext, Classical.choice, Quot.sound\]",line)
assert all(t in v('F6NewOriginalThree.log') for t in ('historical6_rFTTTT_from_fourteen','historical6_rTTTTT_from_fifteen','historical6_full_rTTTFT'))
assert len(times)==len(mods)-3
report=dict(run=47522564387,job=145681953641,head=v('source-commit.txt'),conclusion='success',artifact=15936962145,archive_bytes=len(raw),archive_sha256=sha(raw),bundle_sha256=bundle_sha,bundle_bytes=len(bundle),unpacked_bytes=uncompressed,object_count=len(obj),compiled_object_count=len(times),pinned_dependencies=base,formal=v('formal-base.txt'),mathlib=v('mathlib-base.txt'),lean=v('lean-version.txt'),checked_cubes=facts,source_sha256=src,object_sha256=obj,commands=v('commands.txt').splitlines(),canonical_theorems=v('F6NewOriginalThree.log').splitlines(),canonical_time=times['F6NewOriginalThree'],kernel_seconds=sum(t['seconds'] for t in times.values()),max_rss_kib=max(t['max_rss_kib'] for t in times.values()))
out=D/'stronger-47522564387.json';out.write_text(json.dumps(report,indent=2)+'\n')
dest=D/'stronger-47522564387-parts';dest.mkdir(exist_ok=True)
parts=[]
for i,start in enumerate(range(0,len(raw),1450000)):
 b=raw[start:start+1450000];p=dest/('archive.part%02d'%i);p.write_bytes(b);parts.append(dict(path=p.name,bytes=len(b),sha256=sha(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()))
assert b''.join((dest/r['path']).read_bytes() for r in parts)==raw
(dest/'manifest.json').write_text(json.dumps(dict(artifact=15936962145,run=47522564387,bytes=len(raw),sha256=sha(raw),parts=parts),indent=2)+'\n')
print({k:report[k] for k in ['canonical_time','max_rss_kib','kernel_seconds','object_count','compiled_object_count','bundle_sha256']})
