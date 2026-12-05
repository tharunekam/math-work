"""Independently replay the 244 local witness exclusions as RUP clauses in the original H2 database."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json,subprocess,re,sys,time
from h2_yes5 import Q
from lex import solver
cnf=(Q/'base.cnf').read_bytes();db={i:tuple(map(int,l.split()[:-1])) for i,l in enumerate(cnf.decode().splitlines()[1:],1)}
initial=len(db);cuts=[];steps=0
raw=(Q/'witness-cuts.lrat').read_bytes()
for l in raw.splitlines():
 a=list(map(int,l.split()));p=a.index(0);idx=a[0];c=tuple(a[1:p]);reasons=a[p+1:-1];assert idx==len(db)+1 and all(x>0 for x in c);false=set(c)
 for j,r in enumerate(reasons):
  assert 0<r<idx;clause=db[r];assert not any(-v in false for v in clause);unset=[v for v in clause if v not in false]
  if j==len(reasons)-1:assert not unset
  else:assert len(unset)==1;false.add(-unset[0])
 steps+=len(reasons);cuts.append(c);db[idx]=c
w=[tuple(-int(i) for i in l.split()[1:]) for l in (Q/'witnesses.txt').read_text().splitlines()]
closed=sum(any(set(c)<=set(v) for c in cuts) for v in w);assert closed==416
record={'canonical_cnf_sha256':sha256(cnf).hexdigest(),'source_lrat_sha256':sha256(raw).hexdigest(),'source_lrat_bytes':len(raw),'verified_new_clauses':len(cuts),'clause_lengths':dict(Counter(map(len,cuts))),'original_or_earlier_ordered_hints':steps,'eligible_witnesses':len(w),'closed_by_subset':closed,'remaining':len(w)-closed,'unit_clauses':[c for c in cuts if len(c)==1]}
(Q/'witness-cuts-verified.json').write_text(json.dumps(record,indent=2)+'\n');print(record,flush=True)
for mode in sys.argv[1:]:
 best=None
 for subset in [len(cuts),80,15]:
  select=sorted(cuts,key=lambda k:(len(k),k))[:subset];d=(f'p cnf 1040 {initial+len(select)}\n').encode()+b''.join((' '.join(map(str,c))+' 0\n').encode() for c in (select+list(db.values())[:initial] if mode=='first' else list(db.values())[:initial]+select));t=time.monotonic();p=subprocess.run([solver(),'--plain','--stabilizeonly','--no-chrono','-t','35'],input=d,capture_output=True);m=re.search(rb'(?m)^c conflicts:\s*(\d+)',p.stdout);item={'mode':mode,'n':subset,'exit':p.returncode,'seconds':round(time.monotonic()-t,2),'conflicts':int(m[1]) if m else None,'input_sha256':sha256(d).hexdigest()};(Q/(f'cuts-{mode}-{subset}.json')).write_text(json.dumps(item,indent=2)+'\n');print(item,flush=True)

