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
rows=[]
def area(w):
 return sum(k*(k+1) for k in range(1,101) if w>>(k-1)&1)
for board in boards:
 first=int(board['mask'],16)
 raw=((1<<100)-1)^first
 physical=sorted(q for q in known if (raw&q)==q)
 assert all(math.isqrt(area(q))**2==area(q) for q in physical)
 columns={k:[q for q in physical if q>>(k-1)&1] for k in range(1,101) if raw>>(k-1)&1}
 seen=set();tail=[];wins=[];nodes=0
 def search(need,at):
  global nodes
  nodes+=1
  if not need:
   wins.append([hex(q)[2:] for q in at]);return
  if need in seen:return
  seen.add(need)
  choices=min(([q for q in qs if q&need==q] for k,qs in columns.items() if need>>(k-1)&1),key=len)
  for q in choices:search(need^q,at+[q])
 search(raw,[])
 # Also expose any physical first residual board whose complement has square area.
 for mask in physical:
  remaining=raw^mask;side=math.isqrt(area(remaining))
  if side*side==area(remaining):tail.append([hex(mask)[2:],math.isqrt(area(mask)),hex(remaining)[2:],side])
 rows.append({'first':board['mask'],'compatibleSquareMasks':[hex(q)[2:] for q in physical],'uncoveredLabels':[k for k,x in columns.items() if not x],'exactCoverNodes':nodes,'complete':wins,'singleUnknownResidual':tail})
out={'catalogueSize':len(known),'baselineSha256':hashlib.sha256(encoded).hexdigest(),'extraSources':extra_sources,'rows':rows};(p/'six-350-multisquare.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print([(len(r['compatibleSquareMasks']),len(r['uncoveredLabels']),len(r['complete']),r['singleUnknownResidual']) for r in rows],flush=True)