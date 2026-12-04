from random import Random
from time import monotonic


def attempt(p,g,seed):
 k=p*(p-1); m=2*k; mask=(1<<m)-1; gen=Random(seed)
 powers=[pow(g,i,p) for i in range(p-1)]
 if len(set(powers))!=p-1: return
 b=[i+(p-1)*((i-powers[i])%p) for i in range(p-1)]
 lab=[gen.randrange(2) for _ in b]; b0=[x for x,t in zip(b,lab) if t==0]; b1=[x for x,t in zip(b,lab) if t==1]
 def add(d,L):
  v=0
  for j in L: v|=d<<j
  return (v&mask)|(v>>m)
 bit0=sum((1<<a) for a in b0); bit1=sum((1<<a) for a in b1); d0=add(bit0,b0); d1=add(bit1,b1)
 deficits=[m-add(d,l).bit_count() for d,l in [(d0,b0),(d0,b1),(d1,b0),(d1,b1)]]
 print(p,g,seed,deficits,flush=True)
 if not any(deficits):
  print('SOLUTION',p,g,seed,len(b),flush=True);return True

if __name__=='__main__':
 for p in (401,503,601,709,809,907,1009,1103,1201,1409,1601,2003):
  for g in range(2,20):
   if len({pow(g,i,p) for i in range(p-1)})==p-1:break
  if attempt(p,g,0):break
