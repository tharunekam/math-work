"""Export the 44 original-source RUP additions in DIMACS/LRAT numbering and verify their literal traces."""
import hashlib,json,lzma
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parent;sha=lambda x:hashlib.sha256(x).hexdigest()
raw=(R/'input/inputs/formula.cnf').read_bytes();meta=json.loads((D/'44-source-units.json').read_bytes());assert sha(raw)==meta['original_formula_sha256']
header,body=raw.split(b'\n',1);assert header==b'p cnf 278 21602'
rows=[tuple(map(int,l.split()[:-1])) for l in body.splitlines()]
codes=[]
for k,off in [(2,0),(16,38642)]:
 for d in range(1,1+277//k):codes.extend(off+278*(d-1)+a for a in range(278-k*d))
codes+=list(range(43646,43788));toid={v:i+1 for i,v in enumerate(codes)};assert len(toid)==len(rows)==21602
additional=[];additions=[];varmax=0;hints=0
for i,rec in enumerate(meta['entries'],21603):
 clause=[-v for v in rec['guard']];n=rec['source_unit_rows'];bits=int(rec['packed_ticket']);trace=[]
 for _ in range(n):
  word=bits&0x1ffffff;bits>>=25;trace.append(toid[word&65535])
 assert not bits;additional.append(' '.join(map(str,clause+[0])));additions.append(' '.join(map(str,[i]+clause+[0]+trace+[0])))
 varmax=max(varmax,max(map(abs,clause)));hints+=len(trace)
body44=('\n'.join(additional)+'\n').encode();proof=('\n'.join(additions)+'\n').encode();added=b'p cnf 278 44\n'+body44;full=b'p cnf 278 21646\n'+body+body44
assert len(full.splitlines())==21647 and len(proof.splitlines())==44
# The independent literal replay consumes only the published numbered clauses and their positive LRAT hints.
for j,line in enumerate(proof.splitlines(),21603):
 parts=list(map(int,line.split()));assert parts[0]==j and parts[-1]==0;m=parts.index(0);clause=parts[1:m];hint=parts[m+1:-1]
 known={-x for x in clause};assert len(known)==len(clause)
 for pos,i in enumerate(hint):
  assert 1<=i<=21602
  row=rows[i-1];avail=[l for l in row if -l not in known];assert not any(l in known for l in row)
  if pos+1==len(hint):assert not avail
  else:assert len(avail)==1;known.add(avail[0])
 assert list(map(int,full.splitlines()[j].split()))==clause+[0]
assert hints==1080
packed=lzma.compress(full,preset=3);(D/'frontier6-terminal44.cnf.xz').write_bytes(packed);(D/'terminal44-only.cnf').write_bytes(added);(D/'terminal44-original-additions.lrat').write_bytes(proof)
out=dict(original_sha256=sha(raw),derived_literals_sha256=sha(added),augmented_sha256=sha(full),archive_sha256=sha(packed),lrat_sha256=sha(proof),max_literal=varmax,source_clause_count=21602,added_clause_ids=[21603,21646],all_hints_point_to_original_ids=True,addition_count=44,hint_count=hints,augmented_raw_bytes=len(full),lrat_bytes=len(proof),nonempty_rup_additions_only=True)
(D/'dimacs-lrat-binding.json').write_text(json.dumps(out,indent=2)+'\n');print(out)

