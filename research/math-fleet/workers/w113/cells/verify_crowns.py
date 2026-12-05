"""Check the two single-edge constructions using exact rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
import json
r=Path(__file__).resolve().parent; data=json.loads((r/'H1Exclusions.json').read_text())
edges={(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)}
def adj(i,j):return (min(i,j),max(i,j)) in edges
def cellrows(c):
 rows=[list(q) for q in data['base']];extra=[]
 for (i,j),z in zip(data['pairs'],format(c,'05b')):
  available={i,j}|{k for k in range(5,13) if not adj(i,k) and not adj(j,k)}
  gain=[50*int(k in (i,j))-11 for k in range(13)]
  if z=='1':
   rows.append([1-2*int(k in available) for k in range(13)]);extra.append(gain)
  else:rows.append([-x for x in gain])
 return rows+extra
for i,j,uv in [(0,1,(2,4)),(2,3,(1,4))]:
 avail={i,j}|{k for k in range(5,13) if not adj(i,k) and not adj(j,k)}
 U=set(range(13))-avail
 assert {e for e in edges if set(e)<=U}=={uv}
 assert len({i,j,*uv})==4 and max(i,j,*uv)<5
 assert F(1,2)-(F(1,2)-F(11,50))==F(11,50)
 assert (F(1,2)-F(11,50))**2/2==F(49,1250)<F(1,25)
records=json.loads((r/'strong-root-certificates.json').read_text())
for key,c in records.items():
 R=cellrows(int(key));I,A,B=c['isolates'],c['side_a'],c['side_b']
 assert I&A==I&B==A&B==0
 assert all(not adj(x,y) for x in range(13) for y in range(13) if I>>x&1 and (I|A|B)>>y&1)
 assert all(not adj(x,y) for x in range(13) for y in range(13) for bitset in (A,B) if bitset>>x&1 and bitset>>y&1)
 for mult,target in [(c['core_dual'],[50*(I>>j&1)-11 for j in range(13)]),(c['support_dual'],[2*((I|A|B)>>j&1)-1 for j in range(13)])]:
  assert all(F(v)>=0 for _,v in mult)
  assert all(sum(F(v)*R[i][j] for i,v in mult)==target[j] for j in range(13))
closed={k for k in range(32) if format(k,'05b')[0]=='1' or format(k,'05b')[3]=='1'}
assert sorted(set(data['remaining'])&closed)==[16,20,24,28]
print('Constructive cells',sorted(closed));print('Remaining after contradictions',sorted(set(data['remaining'])-closed))
