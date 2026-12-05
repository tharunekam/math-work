"""Discharge the guard units of each independently checked RUP proof into unconditional source clauses."""
from pathlib import Path
import hashlib,gzip,json,sys
import check
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
def discharge(tags):
 raw=(R/'input/inputs/formula.cnf').read_bytes()
 db=check.cnfguard(raw,[]);n=len(db);lookup={frozenset(c):i for i,c in enumerate(db,1)}
 out=[];results=[];stats=dict(reused=0,tautological=0,guard_support_deletions=0,hints=0);allguards=[]
 def replay(c,s,available):
  known={-l for l in c}|s
  if any(-v in known for v in known):return None
  hints=[]
  for i in available:
   r=db[i-1]
   if any(v in known for v in r):continue
   rem=[v for v in r if -v not in known]
   if not rem:return hints+[i]
   if len(rem)==1:known.add(rem[0]);hints.append(i)
  return None
 for tag in tags:
  inf=json.loads((D/(tag+'-normalized.json')).read_bytes());guard=inf['guard'];dbg=check.cnfguard(raw,guard)
  proof=gzip.decompress((D/(tag+'-normalized.lrat.gz')).read_bytes());assert sha(proof)==inf['raw_sha256']
  mapping={i:(i,set()) for i in range(1,n+1)}
  for i,g in enumerate(guard,n+1):mapping[i]=(None,{g})
  for ln in proof.decode().splitlines():
   t=list(map(int,ln.split()));k=t.index(0);idx=t[0];c=tuple(t[1:k]);h=t[k+1:-1]
   # Derive a global clause by replaying the exact original/earlier lifted implications.
   s=set().union(*(mapping[j][1] for j in h));available=[mapping[j][0] for j in h if mapping[j][0] is not None]
   if any(x in s for x in c):
    stats['tautological']+=1;mapping[idx]=(None,s);continue
   ph=replay(c,s,available);assert ph is not None,(tag,idx,c,s)
   for g in guard:
    if g not in s:continue
    smaller=s-{g};trial=replay(c,smaller,available)
    if trial is not None:s=smaller;ph=trial;stats['guard_support_deletions']+=1
   row=tuple(dict.fromkeys([*c,*(-g for g in guard if g in s)]));key=frozenset(row)
   if key in lookup:
    learned=lookup[key];stats['reused']+=1
   else:
    learned=len(db)+1;lookup[key]=learned;db.append(row)
    out.append((' '.join(map(str,[learned,*row,0,*ph,0]))+'\n').encode());stats['hints']+=len(ph)
   mapping[idx]=(learned,s)
  assert not c and mapping[idx][0] is not None
  final=mapping[idx][0];g=[x for x in guard if x in mapping[idx][1]]
  assert frozenset(db[final-1])==frozenset(-x for x in g)
  results.append(dict(case=tag,source_guard=guard,final_guard=g,global_clause_id=final,original_local_input_sha256=sha(proof),end_of_package=len(db)))
  allguards.append(set(g));print(tag,len(g),len(db)-n,stats,flush=True)
 # Check the discharged chronology from just the 21,602 original rows; every prefix is globally valid.
 data=b''.join(out); known={i:c for i,c in enumerate(db[:n],1)};total=0
 for ln in data.splitlines():
  a=list(map(int,ln.split()));k=a.index(0);idx=a[0];c=a[1:k];h=a[k+1:-1];assert idx==len(known)+1 and h
  assigns={-x for x in c};assert not any(-x in assigns for x in assigns)
  for pos,j in enumerate(h):
   row=known[j];assert not any(x in assigns for x in row)
   rem=tuple(x for x in row if -x not in assigns)
   if pos+1==len(h):assert not rem
   else:assert len(rem)==1;assigns.add(rem[0])
  known[idx]=tuple(c);total+=len(h)
 assert total==stats['hints'] and all(tuple(db[i-1])==v for i,v in known.items())
 packed=gzip.compress(data,6,mtime=0);outdir=D/'global';outdir.mkdir(exist_ok=True)
 (outdir/'three-original-global.lrat.gz').write_bytes(packed)
 cols=('p cnf 278 '+str(len(db)-n)+'\n'+''.join(' '.join(map(str,(*r,0)))+'\n' for r in db[n:])).encode();(outdir/'derived.cnf.gz').write_bytes(gzip.compress(cols,6,mtime=0))
 report=dict(original_sha256=sha(raw),original_count=n,derived_count=len(db)-n,source_and_earlier_hints=total,all_rup_verified=True,proof_sha256=sha(data),proof_compressed_sha256=sha(packed),proof_bytes=len(data),compressed_bytes=len(packed),derived_cnf_sha256=sha(cols),stats=stats,final_original_exclusions=results)
 (outdir/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':discharge(sys.argv[1:])
