"""Replay the only unresolved common tuple using archived exact factor caps.
The compact factor certificate is immutable at Git blob 0170b97ca156222d750f4ecae893133253de710d.
It must be verified separately by pair-factor-refinement/exact_pair_verify.py.
"""
from drive_hybrid_extra import *
U=(13,17,19,23,29,31)
# Verified exact caps already in the earlier pair-factor-refinement compact certificate.
archived=[((13,17),3,3),((13,23),3,2),((17,23),1,3),((13,29),1,2),((19,29),1,4),((19,31),1,5)]
# Latest partial order caps, verified in 1115f8c2 (rough refinement for last).
partial=[((13,31),1,5),((19,31),3,6),((29,31),1,12)]
for S,m,k in archived+partial:
 s=frozenset(S);i=int(m==3);old=R[s][i];a=list(R[s]);a[i]=min(a[i],k);R[s]=tuple(a);print('cap',S,m,old,'->',a[i],flush=True)
if __name__=='__main__':
 out=[]
 for p in (0,1):
  for F in [(),(31,),(19,31),(13,31),(17,31),(23,31),(29,31)]+[(q,) for q in U if q!=31]:
   r=solve(p,U,F,19+p);print(p,F,r['minimum'],len(r['rows']),flush=True)
   if Fraction(r['minimum'])>0:
    out.append(r);break
  else:print('not closed',p,flush=True)
 Path('archive_integrated_positive.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
