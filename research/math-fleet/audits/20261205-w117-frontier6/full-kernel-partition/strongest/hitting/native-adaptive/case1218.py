"""Derive and replay every original AP subcertificate required by original signed guard 1218."""
from pathlib import Path
import gzip, json, sys, subprocess
here=Path(__file__).resolve().parent
roster=here.parents[1]/'historical-six/projected-units/catalogue14/secondary/source-guards.json.gz'
g=json.loads(gzip.decompress(roster.read_bytes()))[1218]
root=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())
src=(root/'input/inputs/formula.cnf').read_bytes()
rows=[tuple(map(int,l.split()[:-1])) for l in src.decode().splitlines()[1:]]
def contradiction(guard):
 assign=set(guard);cause={}
 while True:
  old=len(assign)
  for i,r in enumerate(rows,1):
   if any(v in assign for v in r):continue
   rem=[v for v in r if -v not in assign]
   if not rem:
    used=set()
    def trace(j):
     if j in used:return
     used.add(j)
     for lit in rows[j-1]:
      if -lit in cause:trace(cause[-lit])
    # Follow only earlier causes: later inferences may otherwise create cycles.
    ordered=[];seen=set()
    def go(k,until):
     if k in seen:return
     for q in rows[k-1]:
      if -q in cause:
       j,t=cause[-q]
       if t<until:go(j,t)
     seen.add(k);ordered.append(k)
    go(i,len(cause)+1)
    st=set(guard)
    for j in ordered:
     rr=rows[j-1];assert all(q not in st for q in rr)
     unknown=[q for q in rr if -q not in st]
     if j==ordered[-1]:assert not unknown
     else:assert len(unknown)==1;st.add(unknown[0])
    return ordered
   if len(rem)==1:cause[rem[0]]=(i,len(cause));assign.add(rem[0])
  if old==len(assign):raise AssertionError('no original RUP conflict')
out=here/'canonical1218';out.mkdir(exist_ok=True);seq=[212,208,204,224,228,220];counts=[55743,52078,24748,47696,56696,56924]
hints=[dict(assuming=g+[196],original_hints=contradiction(g+[196])),dict(assuming=g+[-196,-231,-229],original_hints=contradiction(g+[-196,-231,-229])),dict(assuming=g+[-196,231]+[-x for x in seq],original_hints=contradiction(g+[-196,231]+[-x for x in seq]))]
(out/'rup-covers.json').write_text(json.dumps(hints,indent=2)+'\n')
records=[]
for k,x in enumerate(seq):
 ident='1218-under-red231-red'+str(x);guard=g+[-196,231]+[-v for v in seq[:k]]+[x];f=out/(ident+'.json');tmp=out/('request'+str(x)+'.json');tmp.write_text(json.dumps(dict(id=ident,guard=guard)))
 if not f.exists():subprocess.run([sys.executable,str(here/'native_branch.py'),str(tmp),'150',str(out)],check=True)
 d=json.loads(f.read_bytes());assert d['exit']==20 and d['replay']['nodes']==counts[k];records.append(dict(guard=guard,red=x,words=counts[k],record=f.name,raw_sha256=d['raw_sha256']))
end=out/'1218-under-blue196-and231-red229.json';d=json.loads(end.read_bytes());assert d['guard']==g+[-196,-231,229] and d['exit']==20 and d['replay']['nodes']==990037;records.append(dict(guard=d['guard'],words=d['replay']['nodes'],record=end.name,raw_sha256=d['raw_sha256']))
receipt=dict(id=1218,original_guard=g,original_sha256=d['original_sha256'],source_only_covers=hints,original_ordinal_subproofs=records,nodes=sum(r['words'] for r in records))
(out/'complete.json').write_text(json.dumps(receipt,indent=2)+'\n');print('COMPLETE',receipt['nodes'],flush=True)
