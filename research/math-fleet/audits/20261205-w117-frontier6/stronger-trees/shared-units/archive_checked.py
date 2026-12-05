"""Persist each finished Lean object and authenticate its receipt before any following module starts."""
import hashlib,json,lzma,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent;stage=Path('/tmp/w117-frontier6-shared-formal')
end=time.monotonic()+1800
while time.monotonic()<end:
    for group in [16,15]:
        where=D/('F6Strength'+str(group))/'staged-check'
        for file in where.glob('*.json'):
            if file.stem=='complete':continue
            objectfile=stage/(file.stem+'.olean');z=file.with_suffix('.olean.xz')
            if not objectfile.is_file() or z.exists():continue
            try:r=json.loads(file.read_bytes())
            except json.JSONDecodeError:continue
            if r['exit']!=0:continue
            data=objectfile.read_bytes()
            if hashlib.sha256(data).hexdigest()!=r['object_sha256']:continue
            compressed=lzma.compress(data,preset=2);tmp=z.with_suffix('.pending');tmp.write_bytes(compressed);tmp.rename(z)
            print(file.stem,len(compressed),flush=True)
    if all((D/('F6Strength'+str(k))/'staged-check/complete.json').is_file() for k in [16,15]):break
    time.sleep(3)

