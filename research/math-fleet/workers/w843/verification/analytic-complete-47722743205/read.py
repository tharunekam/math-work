from pathlib import Path
from hashlib import sha256
from urllib.request import Request,urlopen
from zipfile import ZipFile
import json,sys
D=Path(__file__).resolve().parent;p=D/'original.zip'
sha='a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee'
if not p.exists():
 with urlopen(Request('https://nightly.link/tharunekam/math-work/actions/artifacts/16023962440.zip',headers={'User-Agent':'W843 original kernel receipt'}),timeout=55)as r:
  with p.open('wb')as f:
   while b:=r.read(1024*1024):f.write(b)
assert p.stat().st_size==30661395 and sha256(p.read_bytes()).hexdigest()==sha
with ZipFile(p)as z:
 assert z.testzip() is None
 print('files',len(z.namelist()))
 for n in z.namelist():
  if n.endswith(('.json','.log','.txt')) and not 'cache' in n and any(s in n for s in ['receipt','ClassicalGap','DensityTail','kernel','summary','platform','source','stdout','result']):
   b=z.read(n)
   if len(b)<1000000:(D/n.replace('/','_')).write_bytes(b)
   print(n,len(b),b[:140])
