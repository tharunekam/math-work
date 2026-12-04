from export_points import vectors
from pell_ec import *
from itertools import combinations,product

def relations_for(t,s,inds,radius):
 a,b,c=1,12*t+7,12*t*t+19*t+8;C=Curve(a,b,c);P=[point(x,a,b,c) for x in known(t,s)]
 T=[None,(F(-a*b),F(0)),(F(-a*c),F(0)),(F(-b*c),F(0))]
 target={p:i for i,p in enumerate(P)}
 multiples=[]
 for ind in inds:
  row={0:None}
  for z in range(1,radius+1):
   row[z]=C.add(row[z-1],P[ind]);row[-z]=C.neg(row[z])
  multiples.append(row)
 sols={}
 for v in sorted(vectors(radius,len(inds)),key=lambda v:sum(map(abs,v))):
  if len(sols)==len(P):break
  q=None
  for i,z in enumerate(v):
   if z:q=C.add(q,multiples[i][z])
  for ti,tors in enumerate(T):
   pt=C.add(q,tors)
   if pt in target:sols.setdefault(target[pt],(v,ti))
 return sols

if __name__=='__main__':
 t,s=pell(1)[0]
 for k in range(1,6):
  for sub in combinations(range(6),k):
   sols=relations_for(t,s,sub,5)
   if len(sols)==6:
    print(sub,sols)
    for T,S in pell(5)[1:]:
     other=relations_for(T,S,sub,5);print('confirmed',T,other==sols)
    raise SystemExit
