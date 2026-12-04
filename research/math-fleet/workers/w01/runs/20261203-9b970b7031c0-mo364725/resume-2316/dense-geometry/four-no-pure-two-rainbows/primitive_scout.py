from orbit_structure import *
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
rr=r['rs'][0]
def det4(a,b,c,d):
 def det3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
 return a[0]*det3(b[1:],c[1:],d[1:])-b[0]*det3(a[1:],c[1:],d[1:])+c[0]*det3(a[1:],b[1:],d[1:])-d[0]*det3(a[1:],b[1:],c[1:])
def run():
 masks=json.load(open('orbit-reps.json'));prim=[];integ=[]
 for m in masks:
  ids=[i for i in range(48)if m>>i&1];g=0
  for cc in combinations((U[i]for i in ids),4):
   g=gcd(g,abs(det4(*cc)))
   if g==1:break
  if g!=1:continue
  prim.append(m)
  rs=[[v[i]for i in ids]for v,ms in rr if any(not(k&~m)for k in ms)]
  sm=smith_normal_form(Matrix(rs),domain=ZZ)
  if all(abs(x)==1 for x in sm.diagonal()if x):integ.append(m)
 print('primitive',len(prim),'saturated',len(integ),'sizehist',Counter(m.bit_count()for m in integ))
 print('samples',[display(m)for m in sorted(integ,key=int.bit_count)[:3]])
 open('integral-reps.json','w').write(json.dumps(integ))
if __name__=='__main__':run()
