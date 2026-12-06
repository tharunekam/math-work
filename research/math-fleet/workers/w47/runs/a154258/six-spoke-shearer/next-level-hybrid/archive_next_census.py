"""Next 20/21 fixed-digit census, combining all previously certified cap rows."""
from drive_hybrid_extra import *
from concurrent.futures import ProcessPoolExecutor
# All 12 exact pair rows from remote compact.json 0170b97c, independently checked.
ARCHIVED=[((11,13),3,3),((13,17),1,2),((13,17),3,3),((17,19),1,2),((11,23),3,6),((13,23),3,2),((17,23),1,3),((11,29),3,3),((13,29),1,2),((19,29),1,4),((11,31),1,4),((19,31),1,5)]
PARTIAL=[((7,29),3,4),((13,31),1,5),((19,31),3,6),((29,31),1,12)]
for S,m,k in ARCHIVED+PARTIAL:
 s=frozenset(S);i=int(m==3);a=list(R[s]);a[i]=min(a[i],k);R[s]=tuple(a)
def task(pu):
 p,u=pu;r=solve(p,u,(),20+p);print(p,u,r['minimum'],len(r['rows']),flush=True);return r
if __name__=='__main__':
 targets=[(p,u) for p in (0,1) for u in combinations(V,6)]
 assert len(targets)==56
 # Independent tasks, results written in deterministic target order.
 with ProcessPoolExecutor(4) as ex:
  rows=list(ex.map(task,targets))
 assert len(rows)==56
 data=json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n';Path('archive-next-census.json').write_text(data)
 for p in (0,1):
  rs=[r for r in rows if r['parity']==p];positive=[r for r in rs if Fraction(r['minimum'])>0]
  print('parity',p,'positive',len(positive),'minimum',min(Fraction(r['minimum']) for r in rs),'rows',sum(len(r['rows']) for r in rs),flush=True)
