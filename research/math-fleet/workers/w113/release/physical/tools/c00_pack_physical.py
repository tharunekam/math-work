"""Bundle one physical geometric cover. Each source-only part is independently hash-checked."""
from pathlib import Path
import sys,io,hashlib,tarfile,json,base64,lzma,os
cell=int(sys.argv[1]);root=Path(__file__).resolve().parent
work=Path(sys.argv[2]).absolute();dst=Path(sys.argv[3]).absolute();dst.mkdir(parents=True,exist_ok=True)
profile='C00Subtree2' if os.environ.get('VEGA_NEGATIVE00_SOURCE') else f'C{cell:02}'
files=json.loads((work/f'{profile}-physical-files.json').read_bytes())
prefix='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1'
parents=['reductions/'+prefix+'.lean','reductions/'+prefix+f'.H{cell//4+1}.R1.lean']
paths={n:root/n for n in parents}
if profile=='C00Subtree2':
 extra='reductions/'+prefix+'.H1.R1.H4.R1.lean';paths[extra]=root/'original00'/extra
paths.update((r['file'],work/r['file']) for r in files);byname={a['file']:a for a in files}
unit=dst/'sources.tar.xz';dig={};h=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(unit,'w:xz',preset=3) as tar:
 for name,path in paths.items():
  x=path.read_bytes();assert len(x)<=524288;digest=h(x)
  if name in byname:assert digest==byname[name]['sha256'] and len(x)==byname[name]['source_bytes']
  assert 'sorry' not in x.decode() and 'admit' not in x.decode()
  dig[name]=digest;info=tarfile.TarInfo(name);info.size=len(x);info.mode=0o644;tar.addfile(info,io.BytesIO(x))
with tarfile.open(unit,'r:xz') as t:
 assert t.getnames()==list(paths) and all(h(t.extractfile(n).read())==s for n,s in dig.items())
buf=unit.read_bytes();parts=[];size=340000
for i in range(0,len(buf),size):
 data=buf[i:i+size];n=f'sources-{len(parts):02d}.xz.b64';(dst/n).write_text(base64.b64encode(data).decode()+'\n');parts.append({'path':n,'sha256':h(data),'bytes':len(data)})
man={'region':cell,'sha256':h(buf),'parts':parts,'paths':list(paths),'files':dig,'physical_cases':[{k:v for k,v in f.items() if k in ('file','node','signed_path','source_bytes')} for f in files]}
(dst/'manifest.json').write_text(json.dumps(man,separators=(',',':'))+'\n');print(h(buf),len(buf),len(parts),len(files))
