"""Start from the two byte-authenticated prior GitHub kernel source receipts."""
import hashlib,io,os,sys,tarfile,zipfile
from pathlib import Path
def sha(data):return hashlib.sha256(data).hexdigest()
audit,formal,receipt=map(Path,sys.argv[1:])
formal.mkdir(exist_ok=True);receipt.mkdir(exist_ok=True)
previous={}
def decoded(filename,digest):
 data=(audit/'kernel-receipts'/filename).read_bytes()
 if sha(data)!=digest:raise ValueError(filename)
 return zipfile.ZipFile(io.BytesIO(data))
def manifest(raw):
 return {name:h for h,name in (line.split() for line in raw.decode().splitlines())}
old=decoded('historical6-rTTTTT-47501172084.zip','0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358')
transfer=decoded('strong-guards-47508180527.zip','1124630966d6598c4730e38b46ec93be315a1619e8ef28f1f57e8d53c20e2d56')
raw=old.read('kernel-source.tar.gz')
source=manifest(old.read('sources.sha256'))
with tarfile.open(fileobj=io.BytesIO(raw),mode='r:gz') as t:
 for name,h in source.items():
  assert Path(name).name==name
  data=t.extractfile(name).read()
  if sha(data)!=h:raise ValueError(name)
  (formal/name).write_bytes(data)
previous.update(manifest(old.read('oleans.sha256')))
extra=transfer.read('Frontier6Generalization.lean')
assert sha(extra)==manifest(transfer.read('sources.sha256'))['Frontier6Generalization.lean']
(formal/'Frontier6Generalization.lean').write_bytes(extra)
for name,h in manifest(transfer.read('oleans.sha256')).items():
 if name in previous:assert h==previous[name]
 previous[name]=h
wrapper=(audit/'guards/Frontier6ReducedChild.lean').read_bytes()
(formal/'Frontier6ReducedChild.lean').write_bytes(wrapper)
mods=old.read('modules.txt').decode().splitlines()
assert len(mods)==41 and set(previous)=={m+'.olean' for m in mods+['Frontier6Generalization']}
assert all(sha((formal/m).read_bytes())==h for m,h in source.items())
(receipt/'expected-oleans.sha256').write_text(''.join(h+'  '+n+'\n' for n,h in sorted(previous.items())))
(receipt/'modules.txt').write_text('\n'.join(mods+['Frontier6Generalization','Frontier6ReducedChild'])+'\n')
(receipt/'source-manifest.sha256').write_text(''.join(sha((formal/(n+'.lean')).read_bytes())+'  '+n+'.lean\n' for n in sorted(mods+['Frontier6Generalization','Frontier6ReducedChild'])))
print('Verified',len(source),'accepted earlier sources, 42 expected prior module objects, and the stronger composition source',sha(wrapper))
