"""Standalone exact verification of the H1 strengthened-cell exclusions."""
import hashlib,json
from itertools import combinations
from pathlib import Path
root=Path(__file__).resolve().parent
file=root/'H1Exclusions.json'
packet=json.loads(file.read_bytes())
edges={(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)}
masks=[m for m in range(8192) if not any(m>>a&1 and m>>b&1 for a,b in edges)]
maximal=sorted(m for m in masks if not any((m|1<<j) in masks for j in range(13) if not m>>j&1))
base=[[int(i==j) for j in range(13)] for i in range(13)]
base += [[2-5*(k>>j&1) for j in range(13)] for k in maximal]
base += [[int(j==a)-int(j==b) for j in range(13)] for a,b in [(5,6),(5,8),(8,9)]]
base += [[-1]*5+[1]*8]
assert packet['base']==base and packet['independent_masks']==maximal
pairs=[ab for ab in combinations(range(5),2) if ab not in edges]
assert [list(ab) for ab in pairs]==packet['pairs']
done=set()
for rec in packet['proofs']:
 cell=rec['cell'];assert 0<=cell<32 and cell not in done;done.add(cell)
 bits=format(cell,'05b');assert rec['bits']==bits
 rows=base.copy();extra=[]
 for (i,j),flag in zip(pairs,bits):
  core={i,j};crown={z for z in range(5,13) if (i,z) not in edges and (j,z) not in edges}
  gain=[50*int(z in core)-11 for z in range(13)]
  if flag=='0':rows.append([-v for v in gain])
  else:rows.append([1-2*int(z in core|crown) for z in range(13)]);extra.append(gain)
 rows+=extra
 assert rec['strict_row']==4
 f=rec['strict_multiplier'];assert isinstance(f,int) and f>0
 total=[f*v for v in base[4]]
 for row in rec['nonnegative_rows']:
  n=row['multiplier'];i=row['index']
  assert type(i)==int and 0<=i<len(rows) and type(n)==int and n>0 and rows[i]==row['coefficients']
  total=[a+n*b for a,b in zip(total,rows[i])]
 assert total==[0]*13
assert packet['remaining']==sorted(set(range(32))-done)
print(json.dumps({'sha256':hashlib.sha256(file.read_bytes()).hexdigest(),'cells_impossible':sorted(done),'cells_remaining':packet['remaining'],'identities':len(done),'verified_coefficients':13*len(done)},indent=2))
