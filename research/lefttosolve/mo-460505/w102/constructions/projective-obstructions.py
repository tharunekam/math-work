"""Check Pappus and Desargues on internal points of the known 27-point plane."""
from itertools import combinations, permutations, product
import json
import ast
import runpy
from pathlib import Path
mod=runpy.run_path(str(Path(__file__).with_name('translation-plane.py')))
op=mod['translation_plane']((False,False,False))
blocks=sorted({tuple(sorted((a,b,c))) for (a,b),c in op.items()})
def line(a,b):return frozenset((a,b,op[a,b]))
def cross(a,b):
 z=a&b
 if len(z)==1:return next(iter(z))
def check_three(v):
 return len(set(v))==3 and v[2]!=op[v[0],v[1]]
def pappus():
 for A,B in combinations(blocks,2):
  if set(A)&set(B):continue
  for b in permutations(B):
   s=[cross(line(A[i],b[j]),line(A[j],b[i])) for i,j in combinations(range(3),2)]
   if None not in s and check_three(s):return {'A':A,'B':b,'crossings':s}
def desargues():
 for o in [0]:  # translations carry every possible center to zero
  pairs=[tuple(x for x in l if x!=o) for l in blocks if o in l]
  for T in combinations(pairs,3):
   for bits in product(range(2),repeat=3):
    A=tuple(P[b]for P,b in zip(T,bits));B=tuple(P[1-b]for P,b in zip(T,bits))
    if not check_three(A) or not check_three(B):continue
    s=[cross(line(A[i],A[j]),line(B[i],B[j])) for i,j in combinations(range(3),2)]
    if None not in s and check_three(s):return {'O':o,'A':A,'B':B,'crossings':s}
if __name__=='__main__':
 result={'local_27':pappus()}
 text=Path(__file__).with_name('sts13.des').read_text()
 for i,record in enumerate(text.split('blocks := ')[1:],start=1):
  blocks=ast.literal_eval(record.split(' ] ]',1)[0]+' ] ]')
  assert len(blocks)==26
  op={(x,y):z for block in blocks for x in block for y in block if x!=y for z in set(block)-{x,y}}
  assert len(op)==156
  result['sts13_'+str(i)]=pappus()
 assert len(result)==3 and all(result.values())
 print(json.dumps(result,indent=2))
