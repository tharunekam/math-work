import itertools,sys,gzip
from collections import Counter
from pathlib import Path
import json
from verify_dual import check
H=int(sys.argv[1]); f=Path('seven-dual-10.json');cert=json.loads(f.read_text())
def profiles(k=0,small=-4,s=0,q=0):
 if q>29-2*H or s+(16-k)*small>-5:return
 if k==16:
  if s==-5 and q==29-2*H:yield []
  return
 for v in range(small,5):
  for tail in profiles(k+1,v,s+v,q+v*v):yield [v]+tail
P=list(profiles())
from seven import models,marks
def solve(row,src,ho):
 p,ba,ha,ga,au0,au1,au2,wa,bb,hb,gb,bu0,bu1,bu2,wb,da,db,x,y,k,mb,q,r=row
 au=[au0,au1,au2];bu=[bu0,bu1,bu2]
 qa=[q>>i&3 for i in (0,2,4)];rb=[r>>i&3 for i in (0,2,4)]
 nA=27-ba-sum(au)-sum(qa);nB=27-bb-sum(bu)-sum(rb)
 wA=wa-sum(u*v for u,v in zip(bu,qa));wB=wb-sum(u*v for u,v in zip(au,rb))
 commonA=max(18-2*ga,17-ga)-da-sum(v*(v-1)//2 for v in qa)
 commonB=max(18-2*gb,17-gb)-db-sum(v*(v-1)//2 for v in rb)
 outside=P[p][:]
 for u in au+bu:outside.remove(u)
 allowed=marks(src,ho,tuple(au+bu));values=sorted(set(outside)); tar=[outside.count(u) for u in values]+[58-ba-bb,7-ga-gb,3*H-ha-hb,nA,nB,wA,wB,18+sum(au)-sum(rb),18+sum(bu)-sum(qa),da-x,db-y]
 length=len(tar); crossWeight=sum(v*(6+u-v) for v,u in zip(qa,bu))+sum(v*(6+u-v) for v,u in zip(rb,au))
 commonS=42+7*(ga+gb)-da-db-2*(x+y)-3*sum(v*(v-1)//2 for v in qa+rb)-crossWeight-(H-da-db)
 bound=[-commonA,-commonB,-commonS];crossbl=9-sum(qa)-sum(rb)
 extra=H-da-db; cols=set()
 for idx,u in enumerate(values):
  wr=outside[:];wr.remove(u)
  loc=[int(u==v) for v in values]
  for b in range(2,7):
   n=9-b-u
   for g in range(1+min(4-u,7-ga-gb)):
    for h in range(min(3*H-ha-hb,H-2)+1):
     w=5*b-17-h-u*(u+1)//2-g
     if 5*b>29+g-(H-h):continue
     for a,c in itertools.product(range(4),repeat=2):
      if a+c>6+u or a>nA or c>nB:continue
      ca=a*(a-1)//2;cb=c*(c-1)//2
      for e in range(int(a<2),min(3-ca,da-x,h)+1):
       for f in range(int(c<2),min(3-cb,db-y,h-e)+1):
        if h-e-f>extra:continue
        for i in range(4-a):
         for j in range(4-c):
          blank=6-a-c-i-j
          if blank>b or i+j>n:continue
          # W contains at most H-k of the residual holes.  Every residual
          # v-hole meeting the marked union subtracts at most one from hW(v).
          # The local forest inequality is independent of the exact hW.
          if b-blank < 1+h-e-f-extra-(ba+bb-26-crossbl):continue
          l=n-i-j
          if l>9:continue
          low=sum(au[:i])+sum(bu[:j])+sum(wr[:l])
          high=sum(au[-i:] if i else [])+sum(bu[-j:] if j else [])+sum(wr[-l:] if l else [])
          options=allowed.get((a,c,i,j,e,f),set())
          if not any(sum(wr[:l])<=w-z<=(sum(wr[-l:]) if l else 0) for z in options):continue
          cols.add(tuple(loc+[b,g,h,a,c,u*a,u*c,i,j,e,f,-ca,-cb,-(a+c)*(a+c-1)//2]))
 return check(cert,row+src+ho,list(cols),tar+bound,length)

for line in open('pairdualpass-10.txt'):
 row=tuple(map(int,line.split())); seen=set()
 for src,ho in set(models(row[-2],row[-1])):
  value=solve(row,src,ho)
  print(row[-2:],src,ho,int(value),flush=True)

