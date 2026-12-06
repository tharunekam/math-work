"""Search complete large consecutive prefixes containing the new distinct 518-square."""
from pathlib import Path
import os,json,subprocess,hashlib,collections,time
from load_corpus import load_corpus
p=Path(__file__).resolve().parent;git=p.parent/'w101-remote-write';os.environ['GIT_NO_LAZY_FETCH']='1'
manifest=json.loads((p/'full-mask-manifest.json').read_bytes());old,encoded=load_corpus(manifest,git)
extra=json.loads((p/'n100-all-pair-anchors.json').read_bytes())['extension_source_blobs']
for h in extra:
 raw=subprocess.check_output(['git','--git-dir',str(git),'cat-file','blob',h]);assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h
 for m,*_ in json.loads(raw)['squares']:old.add(int(m.split('/')[-1],16))
assert len(old)==1452589
board=json.loads((p.parent/'w101-contact/first-distinct-518.json').read_bytes());anchor=sum(1<<(k-1) for k in board['labels']);assert anchor not in old
upto=max(m.bit_length() for m in old|{anchor})
available=[m for m in old if not m&anchor]
print('large-prefix anchor',len(available),'disjoint catalogue inventories; maximum',upto,flush=True)
results=[]
from functools import lru_cache
for n in range(anchor.bit_length(),upto+1):
 total=n*(n+1)*(n+2)//3;target=((1<<n)-1)^anchor
 if total%4:
  results.append({'n':n,'status':'area is not divisible by four'});continue
 boards=[m for m in available if m.bit_length()<=n]
 union=0
 for m in boards:union|=m
 missing=target&~union
 if missing:
  results.append({'n':n,'status':'no complete cover','compatible_boards':len(boards),'missing_raw_labels':[k+1 for k in range(n) if missing>>k&1]});continue
 bylabel=[[] for _ in range(n)]
 for boardmask in boards:
  m=boardmask
  while m:
   b=m&-m;m^=b;bylabel[b.bit_length()-1].append(boardmask)
 keyorder=sorted(range(n),key=lambda k:len(bylabel[k]))
 counts=[0];bound=200000
 @lru_cache(maxsize=200000)
 def search(mask):
  if not mask:return ()
  if counts[0]>=bound:raise TimeoutError
  counts[0]+=1
  best=None
  for k in keyorder:
   if not mask>>k&1:continue
   options=[m for m in bylabel[k] if m&mask==m]
   if not options:return None
   if best is None or len(options)<len(best):best=options
   if len(best)==1:break
  for v in best:
   rest=search(mask^v)
   if rest is not None:return (v,)+rest
  return None
 try:
  found=search(target);status='witness' if found is not None else 'no complete cover'
 except TimeoutError:found=None;status='partial'
 results.append({'n':n,'status':status,'explored':counts[0],'compatible_boards':len(boards),'cover':[hex(v) for v in found] if found is not None else None})
 if found:
  print('WITNESS',n,results[-1],flush=True);break
out={'anchor':board['labels'],'area':518**2,'source_corpus':len(old),'available_disjoint':len(available),'maximum_source_label':upto,'results':results}
(p/'prefix-with-518.json').write_text(json.dumps(out,indent=2)+'\n')
print([(r['n'],r['status'],r.get('missing_raw_labels',[])[:4]) for r in results],flush=True)
