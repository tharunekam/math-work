from pathlib import Path
import hashlib, json, sys
def blob(data): return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
if not __debug__: raise SystemExit("Run with assertions enabled")
if len(sys.argv)!=5: raise SystemExit("Inputs: original Registered.lean, WitegRegisteredStart.lean, WitegRegisteredBalance.lean, new output path")
report=json.loads((Path(__file__).parent/'adapter-review.json').read_text())
original=Path(sys.argv[1]).read_bytes()
assert blob(original)==report['base']['blob'] and hashlib.sha256(original).hexdigest()==report['base']['sha256']
updated=original.decode()
for row,path in zip(report['repairs'],sys.argv[2:4],strict=True):
    source=Path(path).read_bytes()
    assert blob(source)==row['repair_blob']
    start='theorem '+row['name'].split('.')[-1]+' '
    s=source.decode()
    assert s.count(start)==1
    old='\n'.join(original.decode().split('\n')[row['old_first']-1:row['old_last']])
    new='\n'.join(l for l in s[s.index(start):].split('#print axioms')[0].split('\n') if l.strip())
    assert old==row['old'] and new==row['replacement']
    assert old.startswith(start) and updated.count(old)==1 and old.split(':= by',1)[0]==new.split(':= by',1)[0]
    updated=updated.replace(old,new,1)
check=updated
for row in reversed(report['repairs']):
    assert check.count(row['replacement'])==1
    check=check.replace(row['replacement'],row['old'],1)
assert check.encode()==original
data=updated.encode()
assert len(data)<=524288
assert report['temporary_byte_binding']=={'bytes':len(data),'git_blob':blob(data),'sha256':hashlib.sha256(data).hexdigest()}
with Path(sys.argv[4]).open('xb') as handle: handle.write(data)
print(json.dumps(dict(bytes=len(data),git_blob=blob(data),sha256=hashlib.sha256(data).hexdigest(),stock_verdict=None)))
