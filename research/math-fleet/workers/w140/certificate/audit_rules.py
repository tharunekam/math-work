"""Independently interpret the emitted select table and geometric-rule decoder."""
import sys,re
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'geometry-h1'))
import audit_pool_source as audit
orig_lits=audit.dictionaries
CNF=here/'source.cnf'
def rule_rows(src,total,b,width):
 binom=audit.array(src,'binomials'); pp=audit.array(src,'packedPair');starts=audit.array(src,'pairStarts');units=audit.array(src,'ruleUnits');dense=audit.array(src,'denseGroups');of=audit.array(src,'baseOff')
 pg=int(re.search(r'baseMaskRead \(i / (\d+)\)',src)[1]);bm=audit.chunks(src,'baseMask',(b+pg-1)//pg,64)
 choose=lambda n,k:binom[7*n+k]
 def unrank(n,low,k,r):
  out=[]
  for cnt in range(n-1,-1,-1):
   if not k:break
   z=choose(cnt,k-1)
   if r<z:out.append(low);k-=1
   else:r-=z
   low+=1
  if r or k:raise ValueError('invalid subset')
  return out
 def original_col(a,b,c):return 1+560-choose(16-a,3)+(choose(15-a,2)-choose(16-b,2))+(c-b-1)
 def ax(t,a,b):return 1+560+120*(t-1)+(120-choose(16-a,2))+(b-a-1)
 def row(j):
  if j<14560:
   a,b,c,d=unrank(16,0,4,j//8);m=[original_col(a,b,c),original_col(a,b,d),original_col(a,c,d),original_col(b,c,d)];p=(j//2)%4
   x,y,z=[m[n] for n in ((0,1,2),(0,1,3),(0,2,3),(1,2,3))[p]];s=1 if j%2==0 else -1;return [s*x,-s*y,s*z]
  if j<18928:
   a,b,c,d,e=unrank(16,0,5,j-14560);return [-original_col(a,b,c),-original_col(b,c,d),-original_col(c,d,e)]
  if j<26936:
   a,b,c,d,e,f=unrank(16,0,6,j-18928);return [original_col(a,b,c),original_col(b,c,d),original_col(c,d,e),original_col(d,e,f)]
  if j>=35744:
   u=units[j-35744];return [original_col(u%16,(u>>4)%16,(u>>8)%16)*(1 if u>=4096 else -1)]
  lo,hi=0,120
  for _ in range(8):
   if hi<=lo+1:break
   m=(lo+hi)//2
   if starts[m]<=j:lo=m
   else:hi=m
  a,b=pp[lo]%16,pp[lo]//16;t=j-starts[lo];n=b-a-1
  if t==0:return [-ax(3,a,b),-ax(2,a,b)]
  if t==1:return [-ax(1,a,b),-ax(4,a,b)]
  if t<2+n:return [-original_col(a,a+1+(t-2),b),ax(1,a,b)]
  q=t-2-n;cut=2*choose(n,2)
  if q<cut:
   x,y=unrank(n,a+1,2,q//2);s=-1 if q%2==0 else 1
   return [s*original_col(a,x,y),s*original_col(x,y,b),ax(3 if q%2==0 else 2,a,b)]
  x,y,z=unrank(n,a+1,3,q-cut);return [original_col(a,x,y),original_col(x,y,z),original_col(y,z,b),ax(4,a,b)]
 full=[list(map(int,l.split()[:-1])) for l in CNF.read_text().splitlines()[1:]]
 if any(row(j)!=c for j,c in enumerate(full)):raise ValueError('original universe reconstruction failed')
 rs=[]
 for i in range(b):
  mask=bm[i//pg]
  for _ in range(i%pg):mask&=mask-1
  sel=of[i//pg]+(mask&-mask).bit_length()-1
  rs.append([2*((dense[(abs(v)-1)//32]>>(10*((abs(v)-1)%32)))%1024)+(v>0) for v in row(sel)])
 if 'def readLiterals ' in src:
  import audit_learned
  return rs+audit_learned.decode(src,total-b)
 return rs+orig_lits(src,'learned',total-b,width,5,6)
if __name__=='__main__':
 from argparse import Namespace
 import audit_entropy
 audit_entropy.literal_rows=rule_rows
 if len(sys.argv)>3: CNF=Path(sys.argv[3])
 opts=Namespace(source=Path(sys.argv[1]),cnf=CNF,certificate=Path(sys.argv[2]),checker=here.parents[1]/'geometry-h4/lrat-check')
 # The shared audit signals a specialized input representation through this predicate.
 # Dispatch directly on the actual 'originalBase' definition in the unmodified source.
 assert 'def originalBase ' in opts.source.read_text()
 audit.direct(opts)
