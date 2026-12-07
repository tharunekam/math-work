"""Partition the four remaining internal-pivot proposals by ordinary rays in the quotient."""
from importlib.machinery import SourceFileLoader
from itertools import combinations
from pathlib import Path
import numpy as np,json
from collections import Counter
u=SourceFileLoader('u','rank-six-heavy-graphs.py').load_module()
g=SourceFileLoader('g','check-seven-cores.py').load_module()
Q=u.lo;M=u.hi;R=u.rays
def calc(core,z,B):
 C=core['core'];weights=core['weights'];P=set(C);O=g.check(C,B)
 image=np.array([min(g.ray[x],Q[x,z],M[x,z]) for x in range(729)])
 rays=set(image)-{0};oo=set(image[list(O)]);pp=set(image[C]);base=rays-oo
 extra=[]
 for x in R:
  if x==z or x in P or x in O or image[x] not in base or image[x] in pp:continue
  if any(x in (Q[a,b],M[a,b]) for a,b in combinations(C+[z],2)):continue
  hsec={t for a in C[:4] for t in (Q[x,a],M[x,a])}
  if hsec&(O|P|{z}):continue
  # All eight rays are on four distinct single-maximum planes unless x is already known.
  if len(hsec)!=8:continue
  if any(t in O for t in (Q[z,x],M[z,x])):continue
  mask=set(image[list(hsec)])
  if mask&pp or image[x] in mask:continue
  extra.append((int(x),image[x],mask-oo))
 assert len(oo)==81 and len(base)==40
 out=[];degree=Counter()
 for a in (0,1):
  for lost in combinations(sorted(base-pp),3-3*a):
   loss=set(lost);S=base-loss
   new=[x for x,r,h in extra if r not in loss and h<=loss]
   degree[a,len(new)]+=1
   out.append(dict(number_contained_pivot_hosts=a,exterior_to_spread=[int(v) for v in lost],optional_heavies=new))
 return out,degree
def main():
 src=u.unpack('nine-six-flat-census.json');L=json.load(open('templates-282.json'));out=[]
 for row in src:
  for z in row['inside_pivots']:
   r,c=calc(row,z,L[row['layout']]['blocks']);out.append(dict(kernel=row['kernel'],pivot=z,distributions=r));print(z,sorted(c.items()),flush=True)
 import zlib,hashlib,base64
 b=json.dumps(out,separators=(',',':')).encode();Path('inside-quotient-candidates.json').write_text(json.dumps(dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),zlib_base64=base64.b64encode(zlib.compress(b,9)).decode()),separators=(',',':'))+'\n')
if __name__=='__main__':main()
