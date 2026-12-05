"""Classify self-translate stabilizers detected on the 3,481 bare nonvector fragments."""
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
from collections import Counter,defaultdict
import argparse,json,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('bose',H/'bose-plane-forbidden.py');b=module_from_spec(sp);sp.loader.exec_module(b)
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 rows,D,P,ns,prior=b.roots();ns|={443,326,1058}
 files=['nonvector-forbidden-sums','bose-forbidden-sums','pencil-forbidden-sums','symmetric-forbidden-sums']
 masks=[b.read_mask(H/(f+'.json')) for f in files];facts=[];kinds=Counter()
 for f,(_,F,_) in enumerate(rows):
  shifts=defaultdict(list);S=set(F)
  for x,y in combinations(F,2):
   d=b.rep[b.minus(x,y)];assert d!=0
   shifts[d].append(x if b.minus(x,y)==d else y)
  for d,X in shifts.items():
   if len(X)<3:continue
   if len(X)>=4:reason='four common points'
   else:
    t=b.add(X[0],b.add(X[1],X[2]));ds={b.rep[b.minus(x,y)] for x,y in combinations(X,2)}
    if any(u in D and D[u]!=t for u in ds):reason='native prescribed sum'
    elif t==0 and any(u in ns for u in ds):reason='verified nonshort'
    elif any((u,t) in prior or any(b.in_mask(m,u,t) for m in masks) for u in ds):reason='verified forbidden defect'
    else:continue
   assert set(X)<=S and all(b.minus(x,d) in S for x in X)
   facts.append([f,d,sorted(X),reason]);kinds[d]+=1
 out={'specimen':323,'rank_gt_three_fragment_count':len(rows),'inferred_nonvector_stabilizer_cases':facts,'by_short_direction':dict(kinds),'new_forced_short_directions':sorted(set(kinds)-{u for u,t in D.items() if t==0})}
 a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(len(facts),kinds,out['new_forced_short_directions'])
if __name__=='__main__':main()
