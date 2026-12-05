"""Score prospective source-only reductions by their coverage on actual historical terminal states."""
from pathlib import Path
import hashlib,itertools,json,sys
states=Path(sys.argv[1]);prior=Path(sys.argv[2]);selected=Path(sys.argv[3]);out=Path(sys.argv[4]);depth=int(sys.argv[5])
a=json.loads(states.read_bytes());signed=[set(v) if v is not None else None for v in a];N=len(a);assert N==2191
red=[sum(1<<i for i,s in enumerate(signed) if s is not None and v in s) for v in range(279)]
black=sum(1<<i for i,s in enumerate(a) if s is not None)
def load(p):
 return {tuple(sorted(int(l)for l in ln.split() if int(l))) for ln in p.read_text().splitlines() if ln and ln[0]not in 'pc'}
def hashfile(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert hashfile(prior)=='8ea65d6e4368225f8a3719846352b62a18bb8adb800780e68aa4cc8a986eb34f'
assert hashfile(selected)=='2a220f2daa7125988a3b8f01cd4d84a5c8a318207519ec1ac22e2b8573a5ea9e'
remaining=load(prior)-load(selected);assert len(remaining)==1761
count=0;distinct={}
for row in sorted(remaining):
 if any(l>=0 for l in row):continue
 for k in range(1,depth+1):
  for removed in itertools.combinations(row,k):
   least=tuple(l for l in row if l not in removed)
   if least in distinct:continue
   count+=1;mask=black
   for l in least:
    mask&=red[-l]
    if not mask:break
   if mask:distinct[least]=(mask,row,removed)
order=sorted(distinct,key=lambda r:(-distinct[r][0].bit_count(),-len(r),r))
rows=[]
for r in order:
 cover,src,drops=distinct[r]
 rows.append(dict(assumed_candidate=r,origin_catalogue=src,dropped=drops,possible_new_source_guard_count=cover.bit_count(),possible_ids=[i for i in range(N)if cover>>i&1]))
out.parent.mkdir(parents=True,exist_ok=True)
out.write_text(json.dumps(dict(status_sha256=hashfile(states),catalogue_sha256=hashfile(prior),original_source_rup_subtracted=hashfile(selected),all_guard_count=N,already_closed=sum(i is None for i in a),prospective_examined=count,prospective_positive=len(rows),max_deletions=depth,rows=rows),separators=(',',':'))+'\n')
print('positive rows',len(rows),'prospective only',[(r['possible_new_source_guard_count'],len(r['assumed_candidate']),len(r['dropped'])) for r in rows[:20]])
