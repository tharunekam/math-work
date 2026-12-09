from itertools import product
from collections import Counter
import sys
D=lambda a: tuple(a//3**k%3 for k in range(4))
E=lambda a:sum((x%3)*3**k for k,x in enumerate(a))
def mul(a,b):
 t=[0]*7
 for i in range(4):
  for j in range(4):t[i+j]+=a[i]*b[j]
 for k in range(6,3,-1):t[k-4]+=t[k];t[k-3]-=t[k]
 return tuple(t[:4])
A=[[E([x+y for x,y in zip(D(i),D(j))]) for j in range(81)] for i in range(81)]
M=[[E(mul(D(i),D(j))) for j in range(81)] for i in range(81)]
N=[r.index(0) for r in A];I=[0]+[r.index(1) for r in M[1:]]
C=[]
for z in range(81):
 t=1
 for _ in range(9):t=M[t][z]
 C.append(t)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def solve(rows,n):
 piv={}
 for rr in rows:
  r=rr[:]
  for k in range(n):
   if not r[k]:continue
   if k not in piv:
    r=[M[I[r[k]]][v] for v in r];piv[k]=r;break
   q=N[r[k]];r=[A[v][M[q][w]] for v,w in zip(r,piv[k])]
  else:
   if r[-1]:return None,len(piv)
 assert len(piv)==n
 x=[0]*n
 for k in reversed(range(n)):
  t=piv[k][-1]
  for j in range(k+1,n):t=A[t][N[M[piv[k][j]][x[j]]]]
  x[k]=t
 return x,len(piv)
def check(pts,maxpower):
 edges=[]
 for i in range(len(pts)):
  for j in range(i):
   dx=A[pts[i]][N[pts[j]]];dy=A[C[pts[i]]][N[C[pts[j]]]];edges.append((i,j,M[dx][dy],dx,dy))
 pal=sorted({r for _,_,r,_,_ in edges});n=2*len(pts)+len(pal);idx={r:2*len(pts)+k for k,r in enumerate(pal)}
 vals=[D(v) for z in pts for v in (z,C[z])]+[D(r) for r in pal]
 base=[]
 for i,j,r,dx,dy in edges:
  row=[0]*n;row[2*i]=dy;row[2*i+1]=dx;row[2*j]=N[dy];row[2*j+1]=N[dx];row[idx[r]]=2;base.append(row)
 anchors=[0,1,2,3,idx[1]]
 for power in range(1,maxpower+1):
  scale=3**power;rows=[]
  for (i,j,r,_,_),row in zip(edges,base):
   f=sub(vals[idx[r]],mul(sub(vals[2*i],vals[2*j]),sub(vals[2*i+1],vals[2*j+1])))
   assert all(v%scale==0 for v in f)
   rows.append(row+[E([v//scale for v in f])])
  for k in anchors:
   row=[0]*(n+1);row[k]=1;rows.append(row)
  h,rank=solve(rows,n)
  if h is None:return power,rank
  vals=[tuple((x+scale*y)%(3*scale) for x,y in zip(v,D(w))) for v,w in zip(vals,h)]
 return 0,n
if __name__=='__main__':
 hist=Counter();surv=[]
 for line in open(sys.argv[1]):
  if line.startswith('leaf '):
   pts=list(map(int,line.split()[4:]));r=check(pts,5);hist[r]+=1
   if r[0]==0:surv.append(pts)
 print('hist',sorted(hist.items()),'survivors',len(surv))
 for p in surv[:10]:print(p)
