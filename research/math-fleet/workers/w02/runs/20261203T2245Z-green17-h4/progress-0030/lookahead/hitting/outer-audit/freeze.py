"""Freeze the live partition separately from its proof obligations and observational source hashes."""
import hashlib,json,shutil,sys
from audit import HERE,SOURCE
cell=int(sys.argv[1]);source=HERE/f'tail-{cell}';dest=HERE/sys.argv[2]
assert not dest.exists();dest.mkdir()
def digest(b):return hashlib.sha256(b).hexdigest()
for f in source.iterdir():
    if f.is_file():shutil.copyfile(f,dest/f.name)
ledger=json.loads((dest/'evidence-hashes.json').read_text());events=[]
for name,sha in ledger.items():
    if not name.endswith('/run.log'):continue
    full=SOURCE/name;data=full.read_bytes();assert digest(data)==sha
    last=data.splitlines()[-1].decode();assert last in ('UNKNOWN','UNSAT')
    event={'status':last,'log':name,'cube':list(map(int,full.with_name('assumptions.txt').read_text().split()))}
    if last=='UNKNOWN':
        f=full.with_name('last-frontier.json');raw=f.read_bytes();assert digest(raw)==ledger[str(f.relative_to(SOURCE))]
        frame=json.loads(raw);assert frame['assumptions']==event['cube'];event['frames']=frame['frames']
    events.append(event)
(dest/'partition-events.json').write_text(json.dumps(events,separators=(',',':'))+'\n')
manifest={f.name:digest(f.read_bytes()) for f in sorted(dest.iterdir())}
(dest/'SHA256.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(dest,sum(f.stat().st_size for f in dest.iterdir()),digest((dest/'SHA256.json').read_bytes()))
