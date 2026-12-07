"""Search arbitrary multi-square continuations of six physical N=100 side-350 anchors."""
from collections import Counter
from pathlib import Path
import hashlib, json, math, os, subprocess, sys
p=Path(__file__).resolve().parent
corpus=pathlib.Path(os.environ['W101_CORPUS_DIR']).resolve()
git=pathlib.Path(os.environ['W101_GIT_DIR']).resolve()
sys.path.insert(0,str(corpus))
from load_corpus import load_corpus
os.environ['GIT_NO_LAZY_FETCH']='1'
manifest=json.loads((corpus/'full-mask-manifest.json').read_bytes())
known,encoded=load_corpus(manifest, git)
extra_sources=['53405078e9e2ec493af590353f9039b7756d3f16','f3e0b5da86f07132b1ff0b9739a6e07b8d6b6f2a','450dabdaeda199a32f9cd9a5ea5cd49bc26f93fb','0efe899230dd8d14ef6235cd3f9b6c5459ae1a29','5ac60f36e70445311bbedb9362ecfd13b5139f7c']
for h in extra_sources:
 raw=subprocess.check_output(['git','--git-dir='+str(git),'cat-file','blob',h])
 assert hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes([0])+raw).hexdigest()==h
 for rec in json.loads(raw)['squares']:
  a,b,m=rec[0].split('/');assert a==b;known.add(int(m,16))
assert len(known)==1452589
layout=json.loads((p.parent/'six-350-physical-boards.json').read_bytes())
boards=layout if isinstance(layout,list) else layout['boards']
rows=[]
for board in boards:
 first=int(board['mask'],16)
 eligible=sorted(q for q in known if not (first&q))
 bymax={}
 for q in eligible:bymax.setdefault(q.bit_length(),[]).append(q)
 union=0;searchable=[];counts=[];miss148=None
 for n in range(1,281):
  for q in bymax.get(n,[]):union|=q
  if n<first.bit_length():continue
  absent=((1<<n)-1)&~(union|first)
  if not absent:searchable.append(n)
  if n==148:miss148=[k for k in range(1,n+1) if absent>>(k-1)&1]
  if n in (100,148,200,280):counts.append([n,sum(len(v) for j,v in bymax.items() if j<=n),absent.bit_count()])
 raw=((1<<148)-1)^first
 have_single=[]
 for q in eligible:
  if q.bit_length()>148:continue
  tiles=[k for k in range(1,149) if q>>(k-1)&1]
  a=sum(k*(k+1) for k in tiles)
  t=math.isqrt(990**2-a)
  if t*t==990**2-a:have_single.append([format(q,'x'),math.isqrt(a),t])
 rows.append({'first':board['mask'],'arbitraryPrefixCoverageThrough280':searchable,'snapshotsByN':counts,'missingAt148':miss148,'N148oneUnknown':have_single})
out={'catalogue':len(known),'baselineSha256':hashlib.sha256(encoded).hexdigest(),'extraSources':extra_sources,'rows':rows};(p/'anchored350-through280.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print([(r['snapshotsByN'],r['arbitraryPrefixCoverageThrough280'],r['N148oneUnknown']) for r in rows],flush=True)