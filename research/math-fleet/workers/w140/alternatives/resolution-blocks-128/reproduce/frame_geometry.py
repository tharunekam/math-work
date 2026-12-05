"""Independently reconstruct all original geometric clauses and selected dense source rows."""
from inputs import array,chunks
import re

def rule_rows(src,b,cnf):
 binom=array(src,'binomials'); pp=array(src,'packedPair');starts=array(src,'pairStarts');units=array(src,'ruleUnits');dense=array(src,'denseGroups')
 g=int(re.search(r'let frame := baseFrameRead \(i / (\d+)\)',src)[1])
 frame_page=int(re.search(r'def baseFrameRead .+?\.getD \(i % (\d+)\) 0',src)[1])
 frames=chunks(src,'baseFrame',(b+g-1)//g,frame_page)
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
 full=[list(map(int,l.split()[:-1])) for l in cnf.read_text().splitlines()[1:]]
 if any(row(j)!=c for j,c in enumerate(full)):raise ValueError('original universe reconstruction failed')
 rs=[]
 for i in range(b):
  frame=frames[i//g]
  local=i%g
  width=(frame>>16)%16
  sel=(frame%65536)+local+((frame>>(20+local*width))%(1<<width))
  rs.append([2*((dense[(abs(v)-1)//32]>>(10*((abs(v)-1)%32)))%1024)+(v>0) for v in row(sel)])
 return rs

