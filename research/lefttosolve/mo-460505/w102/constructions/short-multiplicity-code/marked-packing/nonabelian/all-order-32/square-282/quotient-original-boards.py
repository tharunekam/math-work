"""Exact equivalence on 4,458 marked positive boards before exterior completion."""
from collections import Counter
from pathlib import Path
import json,runpy
def classes():
 lib=runpy.run_path('quotient-sections.py');sym=lib['actions']()
 seed=json.loads(Path('fifteen-arrays.json').read_text())[0][2]
 # All symmetry maps canonicalize their argument, including the identity.
 orbits={}
 for i,s in enumerate(Path('marked-double-hosts.tsv').read_text().splitlines()):
  r=list(map(int,s.split()));orb=r[1]
  groups=[]
  for mask,extra in zip(r[2::2],r[3::2]):
   marks=[seed[j]for j in range(15)if (mask>>j)&1]
   if extra:marks.append(extra)
   groups.append(marks)
  def act(g):return tuple(sorted(tuple(sorted(g[x]for x in B))for B in groups))
  key=orb,min(map(act,sym[orb]))
  orbits.setdefault(key,[]).append(i)
 return sorted(orbits.values(),key=lambda a:a[0])
if __name__=='__main__':
 groups=classes();Path('original-board-orbits.json').write_text(json.dumps(groups,separators=(',',':'))+'\n')
 print(len(groups),sum(map(len,groups)),Counter(map(len,groups)))
