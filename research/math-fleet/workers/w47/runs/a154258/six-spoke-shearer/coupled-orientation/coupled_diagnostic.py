"""Postprocess archived rank-only table using exact coupled orientation types.
Diagnostic only: old rank bounds and old relaxed Shearer, not latest theorem.
"""
import json,sys
from itertools import product
from fractions import Fraction
V=(7,11,13,17,19,23,29,31)
active=({7,13,19,23,29},{7,13,29})
# 0=zero; 1=A-only; 2=B-only; 3=both directions feasible.
# A type 0 dominates any nonzero type, type 3 dominates 1 or 2.
opts={0:{0,1,2},1:{1},2:{2},3:{1,2}}
C={}
for line in open('orientation-counts.txt'):
 q,b,c,*counts=map(int,line.split());assert len(counts)==25 and sum(counts)>0
 assert not any(counts[5*i+j] for i,j in product(range(5),repeat=2) if i==4 or j==4)
 r={(i,j) for i,j in product(range(4),repeat=2) if counts[5*i+j]}
 C[q,b,c]=r

def dom(x,y):return all(opts[a]>=opts[b] for a,b in zip(x,y))
# Keep only adverse types; free can be conservatively reduced to a loss.
def maximal_bad(r):return sorted(x for x in r if not any(x!=y and dom(x,y) for y in r))
J=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'dualbase_opt29_receipt.json'));summary=[]
width=len(J['rows'][0]['maximum_costs']);assert all(len(r['maximum_costs'])==width for r in J['rows'])
for par in (0,1):
 bases=(0,3) if par==0 else (1,4)
 types={q:maximal_bad(C[q,*bases]) for q in active[par]}
 if par==1:
  assert all(types[q]==maximal_bad(C[q,2,5]) for q in types)
 minima=[Fraction(1)]*width;lim=[None]*width;rows=0;passes=[0]*width;tuples=[]
 Uall=sorted({tuple(r['U']) for r in J['rows'] if r['parity']==par})
 for U in Uall:
  T=sorted(active[par]&set(U));R=[]
  for r in J['rows']:
   if r['parity']!=par or tuple(r['U'])!=U:continue
   z=set(r['zeros']);rest=[q for q in T if q not in z]
   loss=tuple(0 if q in z else 1 if r['mask']>>rest.index(q)&1 else 2 for q in T)
   R.append((loss,[Fraction(r['N']-k,r['N']) for k in r['maximum_costs']]))
  local=[Fraction(1)]*width
  for choices in product(*(types[q] for q in T)):
   rows+=1;good=[]
   for phase in (0,1):
    for loss,bounds in R:
     if all(a in opts[c[phase]] for a,c in zip(loss,choices)):good.append(bounds)
   assert good, (par,U,choices)
   for k,b in enumerate(map(max,zip(*good))):
    local[k]=min(local[k],b)
    if b<minima[k]:minima[k]=b;lim[k]=[U,choices]
  for k,b in enumerate(local):passes[k]+=b>0
  tuples.append({'U':U,'minima':list(map(str,local))})
 summary.append({'parity':par,'types':types,'scenarios':rows,'minima':list(map(str,minima)),'lim':lim,'passes':passes,'tuples':tuples})
 print(par,'types',types,'scenarios',rows,'14..17',list(map(str,minima[14:18])),'passes',passes[14:18])
open('coupled-diagnostic.json','w').write(json.dumps(summary,sort_keys=True,indent=2)+'\n')
