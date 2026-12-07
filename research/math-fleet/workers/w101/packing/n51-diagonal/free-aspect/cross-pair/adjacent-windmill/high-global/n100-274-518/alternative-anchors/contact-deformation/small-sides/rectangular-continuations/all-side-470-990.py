"""Search arbitrary multi-square continuations of six physical N=100 side-350 anchors."""
from collections import Counter
from pathlib import Path
import hashlib, json, math, os, subprocess, sys
p=Path(__file__).resolve().parent
root=p.parent
sys.path.insert(0,str(root/'w101-pattern'))
from load_corpus import load_corpus
os.environ['GIT_NO_LAZY_FETCH']='1'
manifest=json.loads((root/'w101-pattern/full-mask-manifest.json').read_bytes())
known,encoded=load_corpus(manifest, root/'w101-remote-write')
extra_sources=['53405078e9e2ec493af590353f9039b7756d3f16','f3e0b5da86f07132b1ff0b9739a6e07b8d6b6f2a','450dabdaeda199a32f9cd9a5ea5cd49bc26f93fb','0efe899230dd8d14ef6235cd3f9b6c5459ae1a29','5ac60f36e70445311bbedb9362ecfd13b5139f7c']
for h in extra_sources:
 raw=subprocess.check_output(['git','--git-dir='+str(root/'w101-remote-write'),'cat-file','blob',h])
 assert hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes([0])+raw).hexdigest()==h
 for rec in json.loads(raw)['squares']:
  a,b,m=rec[0].split('/');assert a==b;known.add(int(m,16))
assert len(known)==1452589
layout=json.loads((p/'six-350-physical-boards.json').read_bytes())
boards=layout if isinstance(layout,list) else layout['boards']
table=[[sum(k*(k+1) for k in range(8*i+1,8*i+9) if byte>>(k-8*i-1)&1) for byte in range(256)] for i in range(35)]
owners=[int(b['mask'],16) for b in boards];targets=[100,148]
for N in targets:
 total=N*(N+1)*(N+2)//3
 target=math.isqrt(total-350**2)
 assert target**2==total-350**2
 if N==100:assert target==470
 if N==148:assert target==990
 found=[];nless=0
 for mask in known:
  a=sum(table[i][b] for i,b in enumerate(mask.to_bytes((mask.bit_length()+7)//8,'little')))
  if a==target**2:
   found.append(format(mask,'x'));nless+=int(mask.bit_length()<=N)
 print(N,target,len(found),nless,flush=True)
 (p/f'physical-side-{target}.json').write_text(json.dumps({'N':N,'side':target,'catalogue':len(known),'presence':found,'eligibleByRawMaximum':nless,'baselineSha256':hashlib.sha256(encoded).hexdigest(),'extras':extra_sources},separators=(',',':'))+'\n')
