"""Authenticate the entire modular replay and the exact seventeen-guard ordinary kernel theorem."""
from pathlib import Path
import hashlib,io,json,re,tarfile,zipfile
D=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
p=D/'strong-child-47513139978.zip';given=p.read_bytes();assert len(given)==18819462 and sha(given)=='c4c6fbd8ec21e270f2d433494bd7ebcf153c88803dc61c58b981f11163de4224'
z=zipfile.ZipFile(io.BytesIO(given));meta=lambda f:z.read(f).decode().strip()
names=meta('modules.txt').splitlines();assert len(names)==len(set(names))==43
def pairs(f):return {n:h for h,n in (l.split() for l in meta(f).splitlines())}
so=pairs('source-manifest.sha256');ob=pairs('oleans.sha256');prev=pairs('expected-oleans.sha256');assert len(so)==len(ob)==43 and len(prev)==42 and all(ob[k]==v for k,v in prev.items())
assert set(ob)-set(prev)=={'Frontier6ReducedChild.olean'}
assert len(meta('exact-previous-object-matches.txt').splitlines())==42
assert all(l.endswith(': OK') for l in meta('exact-previous-object-matches.txt').splitlines())
archive='exact-kernel-sources-and-objects.tar.gz';raw=z.read(archive);assert sha(raw)==meta('bundle.sha256').split()[0]
manifest=set(meta('bundle-manifest.txt').splitlines());actual={};size=0
with tarfile.open(fileobj=io.BytesIO(raw),mode='r|gz') as t:
 for member in t:
  assert member.isfile() and '/' not in member.name and member.name not in actual
  b=t.extractfile(member).read();actual[member.name]=sha(b);size+=len(b)
assert set(actual)==manifest and all(actual[k]==v for k,v in (so|ob).items())
times={};alllogs=[]
for n in names:
 cmd=meta(n+'.command');assert cmd=='lean -j1 -o '+n+'.olean '+n+'.lean'
 times[n]=meta(n+'.time');assert times[n].endswith('exit=0')
 log=meta(n+'.log');alllogs.append(log);assert not re.search(r'warning:|error:|sorryAx|native_decide',log)
goal=meta('Frontier6ReducedChild.log');title='Green17Bridge.FrontierSix.Reduced.historical6_rTTTTT_excluded_from_seventeen'
assert goal.split("'")[1]==title
assert set(re.search(r'axioms: \[([^\]]+)\]',goal,re.S)[1].replace('\n',' ').replace(' ','').split(','))=={'propext','Classical.choice','Quot.sound'}
assert meta('source-commit.txt')=='3497749428febc74dc7ced4983234e665a048a49'
assert meta('formal-base.txt')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and meta('mathlib-base.txt')=='0df444a360eaa60ab8c11dca51a86af692955474'
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in meta('lean-version.txt')
summary=dict(verified=True,run=47513139978,job=145652724095,head=meta('source-commit.txt'),conclusion='success',artifact=15931756344,artifact_bytes=len(given),artifact_sha256=sha(given),raw_zip_git=hashlib.sha1(b'blob '+str(len(given)).encode()+b'\0'+given).hexdigest(),complete_bundle_sha256=sha(raw),bundle_bytes=len(raw),unpacked_bytes=size,package_members=len(actual),formal=meta('formal-base.txt'),mathlib=meta('mathlib-base.txt'),lean=meta('lean-version.txt'),all_modules=names,matched_previous_oleans=42,commands='lean -j1 -o MODULE.olean MODULE.lean',theorem=title,source_sha256=so['Frontier6ReducedChild.lean'],object_sha256=ob['Frontier6ReducedChild.olean'],axioms=goal,final_timing=times['Frontier6ReducedChild'],timings=times,all_sources=so,all_objects=ob)
(D/'strong-child-47513139978.json').write_text(json.dumps(summary,indent=2)+'\n')
with zipfile.ZipFile(D/'strong-child-47513139978-logs.zip','w') as dest:
 for item in z.infolist():
  if item.filename!=archive:dest.writestr(item,z.read(item.filename))
print(json.dumps({k:v for k,v in summary.items() if k not in ('timings','all_sources','all_objects','all_modules')},indent=2))
