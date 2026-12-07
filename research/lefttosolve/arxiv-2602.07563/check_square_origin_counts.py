"""Exact polynomial reconstruction from the original recurrence (41), and
closed-disk root counts by rational Schur reduction. No pole-centered
Taylor expansion, factorial majorant, or approximate complex root solver.
"""
from fractions import Fraction as F
from math import comb,gcd,lcm
from functools import reduce
from pathlib import Path
import hashlib,json,sys
def poly(k):
 # All previously solved entries use the same live denominator; on solving
 # a fresh affine pivot multiply all the other live entries by that pivot.
 prev={0:[F(1)]}
 for i in range(1,k+1):
  cur={}
  for j in range(i+1):
   if i==j:
    A=prev.get(j-1,[]);B=cur.get(j-1,[]);c=F(k,i)
    p=[(A[r] if r<len(A) else 0)+(c*B[r-1] if 0<r<=len(B) else 0)
       for r in range(max(len(A),1+len(B)))]
   else:
    A=prev.get(j,[]);B=prev.get(j-1,[]);C=cur.get(j-1,[])
    c=F(k*(i-j+1),i);a=F(k*(i-j),i*(k-j))
    p=[(F(A[r],k-j) if r<len(A) else 0)+(B[r] if r<len(B) else 0)+
       (c*C[r-1] if 0<r<=len(C) else 0) for r in range(max(len(A),len(B),1+len(C)))]
    for tab in (prev,cur):
     for q,old in tab.items():
      tab[q]=old+[0]
      for r,v in enumerate(old):tab[q][r+1]-=a*v
   assert all(isinstance(v,(F,int)) for v in p)
   while len(p)>1 and p[-1]==0:p.pop()
   cur[j]=p
   if j-1 in prev:del prev[j-1]
  prev=cur
 p=prev[k]
 assert len(p)==k*(k-1)//2+1 and p[0]==1
 return p
def primitive(p):
 d=lcm(*(F(v).denominator for v in p));q=[int(v*d) for v in p];g=reduce(gcd,q)
 return [v//g for v in q]
def disk(p,a,b): # ascending coefficients of P(a+b*w); disks centered a of radius b
 n=len(p)-1
 return primitive([b**i*sum(comb(j,i)*a**(j-i)*p[j] for j in range(i,n+1)) for i in range(n+1)])
def count(p):
 passed=[];n_in=0
 while len(p)>1:
  a,b=p[0],p[-1];assert abs(a)!=abs(b)
  if abs(a)>abs(b):
   v=[a*x-b*y for x,y in zip(p,p[::-1])][:-1];passed.append('-')
  else:
   v=[b*x-a*y for x,y in zip(p,p[::-1])][1:];passed.append('+');n_in+=1
  while len(v)>1 and not v[-1]:v.pop()
  g=reduce(gcd,v);p=[x//g for x in v]
 assert p[0]!=0
 return n_in,''.join(passed)
def run(last):
 result=[]
 for k in range(3,last+1):
  p=poly(k);gap=F(1,k*(k-2));row={'k':k,'numerator_degree':len(p)-1}
  row['coefficient_sha256']=hashlib.sha256((' '.join(map(str,p))).encode()).hexdigest()
  for nm,a,b in [('origin_unit',0,F(1)),('origin_second_pole',0,1+gap),('center_first_pole',1,gap)]:
   n,sign=count(disk(p,a,b));row[nm]={'interior':n,'boundary':0,'Schur_steps':sign}
  assert row['origin_unit']['interior']==0 and row['center_first_pole']['interior']==1
  print(k,[(key,row[key]['interior']) for key in ('origin_unit','origin_second_pole','center_first_pole')],flush=True)
  result.append(row)
 return result
if __name__=='__main__':
 last=int(sys.argv[1]) if len(sys.argv)>1 else 12
 result=run(last);print('exact counts done',flush=True)
 Path(__file__).with_name('SQUARE_ORIGIN_COUNTS.json').write_text(json.dumps(result,indent=2)+'\n')
