"""Measure reusable token prices and branch divisor geometry in the fixed certificate."""
from pathlib import Path
from collections import Counter,defaultdict
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'certificate'))
from generate_linear_plan import LinearTree,ROOTS
from audit_linear_caps import prime_floor
D=defaultdict(Counter)
key=Counter()
for root in ROOTS:
 t=LinearTree(root)
 for i,(ps,v,N) in t.states.items():
  if t.code[i]!=0:continue
  for q in ps:
   r=prime_floor(q,N);D[q][r]+=1;key[q,N]+=1
counts=sorted(((sum(v.values()),q,len(v)) for q,v in D.items()),reverse=True)
pairs=[(n,q,r) for q,ds in D.items() for r,n in ds.items()]
report={'token_visits':sum(key.values()),'distinct_q_N':len(key),'distinct_q_floor':len(pairs),'distinct_q':len(D),'top_q':counts[:40],'rank_coverage':[{'top_q':k,'visits':sum(x[0] for x in counts[:k]),'distinct_prices':sum(x[2] for x in counts[:k])} for k in [1,3,5,10,15,25,50,100]],'hot_price_pairs':[{'top_entries':k,'visits':sum(x[0] for x in sorted(pairs,reverse=True)[:k])} for k in [10,25,50,100,200,500,1000]]}
(HERE/'shared-singleton-census.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='top_q'}),flush=True)
