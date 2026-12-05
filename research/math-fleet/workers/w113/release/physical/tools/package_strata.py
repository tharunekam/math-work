from pathlib import Path
import io,base64,hashlib,json,lzma,tarfile
here=Path(__file__).resolve().parent
root='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1'
paths=['reductions/'+root+'.lean'];tests=[]
for i in (1,2,3):
 rid=root+f'.H{i}.R1';p=['reductions/'+rid+'.lean']+['proofs/'+rid+f'.H{j}.lean' for j in (1,2,3)]
 lines=(here/f'group{i}.log').read_text().splitlines()
 assert len(lines)==5 and all(s.endswith(' True []') for s in lines)
 assert all(int(row.split()[1])==(here/f).stat().st_size<=524288 for row,f in zip(lines[1:],p))
 paths+=p;tests+=p
buf=io.BytesIO();files={}
with tarfile.open(fileobj=buf,mode='w:xz',preset=3) as tar:
 for p in paths:
  body=(here/p).read_bytes();info=tarfile.TarInfo(p);info.size=len(body);info.mode=0o644;tar.addfile(info,io.BytesIO(body));files[p]=hashlib.sha256(body).hexdigest()
z=buf.getvalue();out={'paths':paths,'test_paths':tests,'files':files,'sha256':hashlib.sha256(z).hexdigest(),'archive':base64.b64encode(z).decode()}
(here/'three-strata-verification.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(len(z),out['sha256'],len(tests))
