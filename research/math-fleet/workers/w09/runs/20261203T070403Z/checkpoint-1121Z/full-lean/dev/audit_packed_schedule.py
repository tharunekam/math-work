"""Read the emitted Lean data independently and validate every active segment and ref id."""
from collections import defaultdict
from hashlib import sha256
import json,re
from pathlib import Path
own=Path(__file__).resolve().parent.parent
source=own/'ActivePartitions.lean'; refsource=own.parent/'uniform/group-refs-witness.jsonl'
refs=defaultdict(list)
for serial,ln in enumerate(refsource.read_text().splitlines()):
 r=json.loads(ln);refs[r['g']].append((serial,r))
rows={int(g):json.loads('['+v+']') for g,v in re.findall(r'def packed(\d+) : Array ℕ := #\[([^\]]*)\]',source.read_text())}
assert set(rows)==set(range(2,40))
seen=set();segments=triples=ratio_edges=0
for g in range(2,40):
 stop=next((n for n in range(40,229) if g>=15 and (n+2)*g**(2*g)<=8*n*(g-1)**(2*g)),229)
 for k in range(115):
  lo=max(5,2*k-1,min(40,g+2)); hi=min(228,(34*k+2)//3,stop-1)
  x=rows[g][k] if k<len(rows[g]) else 0
  fuel=13
  while lo<=hi:
   d,x=x%8192,x//8192
   assert d and fuel>0
   fuel-=1
   i,top=divmod(d-1,256);serial,r=refs[g][i];seen.add(serial)
   assert lo<=top<=hi
   assert any(k==k1 and l1<=lo and top<=r1 for k1,l1,r1 in r['intervals'])
   a,c=r['lower'];A,C=r['upper'];capU,capV=r['caps'];b=2*k-2
   assert k<=lo and b<=lo and 0<=a<=A<=g and 0<=c<=C<=g
   assert a<=max(g-k,0) and c<=max(0,g-max(0,top-b))
   assert min(g,top-k)<=A or capU<=A
   assert min(g,b)<=C or capV<=C
   if r['method']!='pointwise':
    for n,s,j,w in [(lo,lo-k,a,r['us']),(top,b,c,r['vs'])]:
     assert all(v>0 for v in w)
     for t,(u,v) in enumerate(zip(w,w[1:]),j):
      if g-t<=n-s:
       assert v*(t+1)*(n-s-g+t+1)<=u*max(s-t,0)*(g-t)
       ratio_edges+=1
   segments+=1;triples+=top-lo+1;lo=top+1
  assert x==0
skip={404,405,424,425,*range(443,499)}
assert seen==set(range(499))-skip
def h(p):return sha256(p.read_bytes()).hexdigest()
report={'caveat':'independent exact Python audit, not a Lean kernel receipt','records_used':len(seen),'skipped':sorted(skip),'dimension_intervals':segments,'parameter_triples':triples,'applicable_adjacent_ratio_checks':ratio_edges,'packed_source_sha256':h(source),'reference_file_sha256':h(refsource),'script_sha256':h(Path(__file__))}
(own/'dev/active-audit.json').write_text(json.dumps(report,indent=2)+'\n')
print({k:v for k,v in report.items() if k not in ('skipped','script_sha256','reference_file_sha256','packed_source_sha256','caveat')})
