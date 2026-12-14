from fractions import Fraction as F
from collections import Counter
from functools import lru_cache

def I(w, es):
 p={0:1}
 for e in es:
  for v,c in list(p.items()):p[v+e]=p.get(v+e,0)-c
 return sum((F(c*w,w+v) for v,c in p.items() if c),F(0))
hist=[12,107,4,2,1,0]
def vals(a,b,c):
 g=[I(a,[3*c]+[a+2*b]*3+[3*a]*(5-j)) for j in range(6)]
 h=I(b,[2*b]+[2*a+b]*6);i=I(c,[a+2*c]*6)
 star=101+sum(2*v*x for v,x in zip(hist,g))
 return (120*star+7560*h+5040*i)/(9**5-9),g,star
base=(100000,301737,246479)
prev=vals(*base)[0]
best=(prev,base)
# rational search at finer grid, exact score
for scale,step in [(10,1),(10,2),(10,5)]:
 a,b,c=[x*scale for x in best[1]]
 for db in range(-step*3,step*3+1,step):
  for dc in range(-step*3,step*3+1,step):
   v=vals(a,b+db,c+dc)[0]
   if v>best[0]: best=v,(a,b+db,c+dc)
print('best',best[1],float(best[0]),'gain',float(best[0]-prev));print('floor',best[0].numerator*10**50//best[0].denominator)
# verify all relaxed state comparisons
v,g,star=vals(*best[1]);f=[I(1,[5]*(4-j)) for j in range(5)];B=g[1]-g[0];K=(g[5]-g[0]-5*B)/10;A=(f[4]-f[0])/4
worst=None;n=0
for m in range(127):
 for U in range(max(0,84-4*m),85):
  D=4*m-84+U
  if U+D<12 or D>5*(84-U) or (U==0 and m<=25):continue
  Q=min(2*D,5*(3*(U+D)-36)//6)
  if m==26 and U==0:Q=min(Q,19)
  loss=max(A*6*U,(f[4]-f[3])*6*U-(f[4]-2*f[3]+f[2])*(U*(U-1)//2))
  upper=f[4]*(126-m)-loss+2*(g[0]*126+B*5*m+K*(D+Q));gap=upper-star
  assert gap<0,(m,U,gap)
  if worst is None or gap>worst[0]:worst=(gap,m,U)
  n+=1
print('comparisons',n,'worst',float(worst[0]),worst[1:]);print('exact density',v)
