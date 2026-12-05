"""Strictly verify the independent unit-closure trace, then extract only the ancestors of the final contradiction."""
from pathlib import Path
from hashlib import sha256
import json,gzip,sys
from collections import Counter
from h2_yes5 import Q
def run(p):
 cnf=(Q/'base.cnf').read_bytes();db={i:tuple(map(int,l.split()[:-1])) for i,l in enumerate(cnf.decode().splitlines()[1:],1)};n=len(db);learned={};last=n
 for l in p.open():
  a=list(map(int,l.split()));z=a.index(0);i=a[0];c=tuple(a[1:z]);h=tuple(a[z+1:-1]);assert i>last and a[-1]==0;last=i;false=set(c)
  for j,ref in enumerate(h):
   assert 0<ref<i;row=db[ref];assert not any(-s in false for s in row);unset=[s for s in row if s not in false]
   if j==len(h)-1:assert not unset
   else:assert len(unset)==1;false.add(-unset[0])
  learned[i]=h;db[i]=c
 assert not db[last];wanted=set();todo=[last]
 while todo:
  i=todo.pop()
  if i in wanted:continue
  wanted.add(i);todo.extend(learned.get(i,()))
 lrn=sorted(i for i in wanted if i>n);src=sorted(i for i in wanted if i<=n);H=sum(len(learned[i]) for i in lrn);L=sum(sum(k>n for k in learned[i]) for i in lrn)
 tgt=Q/(p.stem+'-core.lrat.gz')
 with tgt.open('wb') as b,gzip.GzipFile(fileobj=b,mode='wb',filename='',mtime=0) as f:
  for i in lrn:f.write((' '.join(map(str,(i,*db[i],0,*learned[i],0)))+'\n').encode())
 rec={'source':p.name,'source_sha256':sha256(p.read_bytes()).hexdigest(),'base_cnf_sha256':sha256(cnf).hexdigest(),'all_learned_replayed':len(learned),'retained':len(lrn),'inputs':len(src),'hints':H,'learned_hints':L,'learned_literals':sum(len(db[i]) for i in lrn),'compressed_lrat_bytes':tgt.stat().st_size,'compressed_lrat_sha256':sha256(tgt.read_bytes()).hexdigest(),'input_indices':src,'learned_ids':lrn}
 (Q/(p.stem+'-core.json')).write_text(json.dumps(rec,indent=2)+'\n');print({k:v for k,v in rec.items() if k not in ('input_indices','learned_ids')},flush=True)
if __name__=='__main__':
 run(Q/sys.argv[1])

