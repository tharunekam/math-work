"""Freeze independently replayed successful direct cases using fixed original guards and file hashes."""
from pathlib import Path
import gzip,json,hashlib,sys,subprocess
here=Path(__file__).resolve().parent;root=here/'new-direct';target=Path(sys.argv[1]);target.mkdir(parents=True,exist_ok=True);scope=json.loads((here/'portfolio-direct/scope.json').read_bytes());roster=json.loads((here.parent/'regional-first-four/canonical-roster.json').read_bytes());assert len(roster)==2191
results=[]
skip=set(map(int,sys.argv[2:]))
for p in sorted(root.glob('[0-9]*.json')):
 r=json.loads(p.read_bytes());i=int(r['id'])
 if r['exit']!=20 or i in skip:continue
 assert i in scope['already_local_first20'] and r['guard']==roster[i]
 b=gzip.decompress((root/f'{i}.u16.gz').read_bytes());assert len(b)==2*r['replay']['nodes'] and hashlib.sha256(b).hexdigest()==r['raw_sha256']
 case=target/str(i);subprocess.run([sys.executable,str(here/'checkpoint.py'),'new-direct',str(case),p.name,f'{i}.u16.gz'],check=True)
 results.append(dict(id=i,guard=roster[i],raw_sha256=r['raw_sha256'],words=r['replay']['nodes'],conflicts=r['replay']['true_conflicts'],manifest=str(i)+'/manifest.json'))
(target/'verified.json').write_text(json.dumps(dict(roster_sha256='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612',original_sha256=scope['source_sha256'],records=results,words=sum(x['words']for x in results)),indent=2)+'\n')
print('IDS',[(r['id'],r['words'])for r in results]);print('FILES',sum(1 for p in target.rglob('*')if p.is_file()))
