from math import prod,comb

def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c

def polynomial(E,r,Q):
 N=Q-E+1;M=6*Q+E
 a=[1];b=[1]
 for _ in range(2):
  a=mul(a,[N-r,1]);b=mul(b,[N,1])
 for j in range(1,7):
  for _ in range(3):
   a=mul(a,[M+j,6]);b=mul(b,[M-r+j,6])
 return [x-y for x,y in zip(a,b)]

def exact(E,r,q):
 N=q-E+1;M=6*q+E
 return (N-r)**2*prod(M+j for j in range(1,7))**3-N**2*prod(M-r+j for j in range(1,7))**3

def cutoff(E,r):
 lo=E+r;hi=max(lo,(10*E+9*r+2)//3)
 assert min(polynomial(E,r,hi))>=0
 while lo<hi:
  m=(lo+hi)//2
  if min(polynomial(E,r,m))>=0:hi=m
  else:lo=m+1
 return lo
if __name__=='__main__':
 rows=[]
 for r in range(1,215):
  old=max(74+r+1,(740+9*r+2)//3)
  q=cutoff(74,r);p=polynomial(74,r,q)
  assert min(p)>=0 and p[0]==exact(74,r,q)
  assert q==74+r or min(polynomial(74,r,q-1))<0
  rows.append((r,old,q,old-q,exact(74,r,q-1)<0))
 print('rows',len(rows),'total saving',sum(x[3] for x in rows),'all actual sharp',sum(x[4] for x in rows))
 print('sample', [rows[i-1] for i in [1,43,55,100,150,181,214]])
 print('max saving',max(rows,key=lambda x:x[3]))
