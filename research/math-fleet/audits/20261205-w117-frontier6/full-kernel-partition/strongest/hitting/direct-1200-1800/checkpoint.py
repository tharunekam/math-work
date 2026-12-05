"""Archive each newly refuted immutable guard once, with complete independently replayable ordinals."""
from pathlib import Path
import gzip,hashlib,io,json,sys,zipfile
root=Path(__file__).resolve().parent;idx=int(sys.argv[1]);seen=set();hashval=lambda b:hashlib.sha256(b).hexdigest()
for num in range(1,idx):
 q=json.loads((root/f'checkpoint-{num}.json').read_bytes());seen.update(q['canonical_ids'])
locked=root/f'checkpoint-{idx}.json'
if locked.exists():raise ValueError('checkpoint already finalized')
eligible=[]
for p in root.glob('*.json'):
 if not p.stem.isdecimal() or int(p.stem)in seen:continue
 rec=json.loads(p.read_bytes());i=int(p.stem)
 if not rec.get('source_checked'):continue
 b=(root/f'{i}.u16.gz').read_bytes();raw=gzip.decompress(b)
 assert rec['canonical_id']==i and hashval(raw)==rec['original_ordinal_sha256'] and hashval(b)==rec['compressed_sha256'] and len(raw)//2==rec['original_proof']['nodes']
 eligible.append((i,rec))
eligible.sort();assert eligible
files=[];buf=io.BytesIO();z=zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6)
def flush():
 global buf,z
 z.close();name=f'checkpoint-{idx}-part{len(files):02}.zip';b=buf.getvalue();(root/name).write_bytes(b);files.append(dict(file=name,bytes=len(b),sha256=hashval(b)));buf=io.BytesIO();z=zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6)
for i,r in eligible:
 fileset=[(p.name,p.read_bytes())for ext in ['json','u16.gz']for p in [root/f'{i}.{ext}']]
 if buf.tell() and buf.tell()+sum(len(b)for _,b in fileset)>680000:flush()
 for name,b in fileset:z.writestr(name,b)
flush();z.close()
doc={'source_lean_trie_git':'858730a9e0d947ca88c10b054d97980925d7640e','source_roster_sha256':'31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612','canonical_ids':[i for i,r in eligible],'new':len(eligible),'cumulative':len(eligible)+len(seen),'total_nodes':sum(r['original_proof']['nodes']for _,r in eligible),'original_conflicts':sum(r['original_proof']['true_conflicts']for _,r in eligible),'archives':files,'full_H4_proved':False}
locked.write_text(json.dumps(doc,indent=2)+'\n');print(json.dumps({k:v for k,v in doc.items()if k!='canonical_ids'}))
