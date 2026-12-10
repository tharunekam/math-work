import hashlib, io, json, os, shutil, subprocess, sys, tarfile, urllib.request
from pathlib import Path
import zstandard
R=Path(sys.argv[1]).resolve();R.mkdir(parents=True,exist_ok=True)
URL='https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst'
PREFIX='lean-4.33.1-linux/'
EXPECTED='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
INIT_MANIFEST='549a1696a8bc03edeea8ebde5cd270de423c1ffcad28ce79c7364c98010ba03c'
class HashReader(io.RawIOBase):
 def __init__(self,raw):self.raw,self.h,self.n=raw,hashlib.sha256(),0
 def readable(self):return True
 def read(self,n=-1):
  b=self.raw.read(n);self.h.update(b);self.n+=len(b);return b
 def readinto(self,b):
  d=self.read(len(b));b[:len(d)]=d;return len(d)
def is_init(rel):
 return (rel.startswith('lib/lean/Init/') or rel.startswith('lib/lean/Init.')) and rel.endswith(('.olean','.olean.server','.olean.private'))
def keep(rel):
 p=Path(rel)
 return rel in ('bin/lean','bin/leanchecker') or (p.parent==Path('lib') and '.so' in p.name and not p.name.startswith(('libLLVM','libclang'))) or (p.parent==Path('lib/lean') and '.so' in p.name) or is_init(rel)
links,entries,total,init_bytes=[],[],0,0
with urllib.request.urlopen(URL,timeout=60) as response:
 raw=HashReader(response)
 dec=zstandard.ZstdDecompressor().stream_reader(raw,closefd=False)
 with tarfile.open(fileobj=dec,mode='r|') as arc:
  for m in arc:
   if not m.name.startswith(PREFIX):continue
   rel=m.name[len(PREFIX):];p=Path(rel)
   if not rel or p.is_absolute() or '..' in p.parts or not keep(rel):continue
   if m.issym() or m.islnk():links.append((rel,m.linkname,m.issym()));continue
   if not m.isfile():continue
   if shutil.disk_usage(R).free<m.size+64*1024**2:raise RuntimeError('Insufficient free disk before '+rel)
   out=R/rel;out.parent.mkdir(parents=True,exist_ok=True);h=hashlib.sha256()
   with arc.extractfile(m) as src,out.open('wb') as dst:
    while b:=src.read(1024**2):dst.write(b);h.update(b)
    dst.flush();os.fsync(dst.fileno())
   assert out.stat().st_size==m.size,rel
   out.chmod(m.mode&0o777);total+=m.size
   if is_init(rel):entries.append((rel,h.hexdigest()));init_bytes+=m.size
 while dec.read(1024**2):pass
 while raw.read(1024**2):pass
 assert raw.n==570405234 and raw.h.hexdigest()==EXPECTED
assert len(entries)==1893 and init_bytes==370455688
manifest=hashlib.sha256(''.join(p+'\0'+h+'\n' for p,h in sorted(entries,key=lambda pair:Path(pair[0]))).encode()).hexdigest()
assert manifest==INIT_MANIFEST
for rel,target,symbolic in links:
 out=R/rel;out.parent.mkdir(parents=True,exist_ok=True)
 if symbolic:
  assert (out.parent/target).resolve().is_relative_to(R)
  if not out.exists() and not out.is_symlink():out.symlink_to(target)
 else:
  assert target.startswith(PREFIX)
  src=R/target[len(PREFIX):]
  if src.exists() and not out.exists():os.link(src,out)
for exe in ('lean','leanchecker'):
 d=subprocess.run(['ldd',str(R/'bin'/exe)],capture_output=True,text=True,check=True)
 assert 'not found' not in d.stdout,d.stdout
version=subprocess.check_output([str(R/'bin/lean'),'--version'],text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
receipt=dict(archive_sha256=EXPECTED,archive_bytes=raw.n,selected_bytes=total,init_files=len(entries),init_bytes=init_bytes,init_manifest_sha256=manifest,version=version)
(R/'runtime-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
