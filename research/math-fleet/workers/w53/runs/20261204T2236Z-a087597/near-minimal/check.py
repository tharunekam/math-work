from fractions import Fraction
from itertools import product
import json,hashlib,pathlib

def delta(m):
 digits=list(map(int,str(m)));return int('0'+''.join(str(abs(a-b)) for a,b in zip(digits,digits[1:])))

def carry(e):
 r=(-e)%9;return r if r else (0 if e>=0 else 9)

counts={};total=0
for phase in [(2,0,4),(8,0,8),(5,1,20)]:
 a,r,alpha=phase;bs=0
 for b in range(-201,202,2):
  vals=[]
  for s in range(10,17):
   X=10**s;y=alpha*X+b
   if y%6!=3:continue
   n=(y//3-1)//2;m=n*(n+1)//2; A,B,E=a*10**r,alpha*b//4,(b*b-9)//8;c0=carry(E);c1=carry(B-c0)
   assert m == ((A-c1)//9)*X**2+((c1*X+B-c0)//9)*X+(c0*X+E)//9
   if len(str(m))!=2*s+r or int(str(m)[0])!=a:continue
   d=delta(m);assert abs(y*y-8*a*10**(2*s+r))<=80*d+81;vals.append((X,d));total+=1
  if len(vals)>2:
   slope=Fraction(vals[1][1]-vals[0][1],vals[1][0]-vals[0][0]);intercept=vals[0][1]-slope*vals[0][0];assert slope>0 and 8*intercept+1!=0 and all(d==slope*X+intercept for X,d in vals);bs+=1
 counts[str(phase)]=bs
print(json.dumps(dict(scope='bounded verification of stabilized decimal formulas',phase_offsets=counts,terms=total,sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()),indent=2))
