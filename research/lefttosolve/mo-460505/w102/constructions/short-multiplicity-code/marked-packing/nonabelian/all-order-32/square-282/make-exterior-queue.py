"""Construct a disjoint queue of previously uncovered physical H-section source boards."""
from pathlib import Path
import json,hashlib
def prepare():
 groups=json.loads(Path('original-board-orbits.json').read_text())
 done=set(range(591));counts={}
 for b in (591,1900,3200):
  data=Path(f'lane-{b}.receipt').read_bytes().splitlines(keepends=True)
  n=0
  for i,line in enumerate(data):
   if not line.endswith(b'\n'):break
   src=int(line.split()[0]);assert src==b+i;done.add(src);n+=1
  counts[str(b)]=n
 groups.sort(key=lambda g:g[0]);solved=[g for g in groups if done.intersection(g)];tasks=[g[0]for g in groups if not done.intersection(g)]
 rows=Path('marked-double-hosts.tsv').read_text().splitlines()
 def complexity(i):
  r=list(map(int,rows[i].split()));unknown=sum(x.bit_count()==2 for x in r[2::2])
  return unknown,-len({p for p in r[3::2]if p}),i
 tasks.sort(key=complexity)
 spec=dict(original_sources=4458,orbits=len(groups),completed_prior_sources=len(done),covered_orbits=len(solved),covered_sources=sum(map(len,solved)),prior_lane_sizes=counts,
  lanes=[tasks[j::3]for j in range(3)],unreserved=0)
 Path('rank-six-exterior-queue.json').write_text(json.dumps(spec,separators=(',',':'))+'\n')
 print({k:v for k,v in spec.items()if k!='lanes'},'remaining',len(tasks))
if __name__=='__main__':prepare()
