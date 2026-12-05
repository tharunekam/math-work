"""Make and verify deterministic transport parts for a kernel artifact that exceeds the connector payload limit."""
from pathlib import Path
import json,hashlib,sys,tempfile
D=Path(__file__).resolve().parent
name=sys.argv[1];receipt=json.loads((D/(name+'.json')).read_bytes())
p=D/(name+'.zip');raw=p.read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest();git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha(raw)==(receipt.get('archive_sha256') or receipt['artifact_sha256']) and git(raw)==receipt['raw_zip_git']
parts=Path('/tmp')/('w117-f6-'+name+'-parts');parts.mkdir(exist_ok=True);link=D/(name+'-parts')
if not link.is_symlink():link.symlink_to(parts,target_is_directory=True)
m=[]
for i in range(0,len(raw),1500000):
 b=raw[i:i+1500000];n=f'part-{len(m):02}.bin';(parts/n).write_bytes(b);m.append(dict(path=n,offset=i,bytes=len(b),sha256=sha(b),git_blob=git(b)))
assert b''.join((parts/r['path']).read_bytes() for r in m)==raw
(parts/'manifest.json').write_text(json.dumps(dict(artifact=receipt['artifact'],run=receipt['run'],size=len(raw),sha256=sha(raw),git_blob=git(raw),parts=m,joined_name=p.name),indent=2)+'\n');print(len(m),sha(raw))
