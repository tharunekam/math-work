"""Seek an exact limitation for independent-base and weighted-Mantel filters."""
from equality_face import *
from functools import reduce
from operator import or_
import numpy as np
A=np.array([1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1])
hom=[int(l.split()[0]) for l in open('audit-upstream/vega-c5-hom-maxima.txt')]
def bits(ms):return np.array([[(m>>v)&1 for v in range(16)] for m in ms])
ind=bits(INDS);anti=bits([ALL^reduce(or_,[N[v] for v in MEM(i)],i) for i in INDS]);R=bits(N)
cycles=[c for c in range(65536) if c.bit_count()==5 and all((c&N[v]).bit_count()==2 for v in MEM(c))]
bad=bits([sum(1<<v for v in range(16) if (N[v]&c).bit_count()<=1) for c in cycles])
extra=bits([sum(1<<v for v in MEM(ALL^c) if (N[v]&c).bit_count()==2) for c in cycles])
for C in cycles:
 f=bits([C])[0]
 for t in range(75,99):
  a=(100-t)*5*A+t*62*f;D=31000
  if a[:8].sum()>D/2 or a[MEM(38144)].sum()>a[MEM(27136)].sum():continue
  if 300*min(a[MEM(ALL^m)].sum() for m in hom)<=D:continue
  if 5*np.min(13*(bad@a)+6*(extra@a))<=2*D:continue
  x=ind@a;tt=anti@a
  if 25*np.max(tt*(10*x-D))>=10*D*D:continue
  r=D//2-x
  costs=(ind*a)@R.T
  costs=costs+ind*D
  order=np.argsort(costs,axis=1);cx=np.take_along_axis(costs,order,axis=1)
  weights=a[order];prefix=np.cumsum(weights,axis=1)-weights
  fills=np.clip(r[:,None]-prefix,0,weights)
  E=4*(cx*fills).sum(axis=1)+r*r
  if 25*E.min()<=2*D**2:continue
  print('cycle',C,'t',t,'weights',a.tolist(),'den',D,'best M upper',F(int(E.min()),2*D*D),'arg',INDS[E.argmin()])
  print('max heavy',F(int(np.max(tt*(10*x-D))),10*D*D),'deletion',min(a[MEM(ALL^m)].sum() for m in hom),'alpha',F(int(x.max()),D))
  raise SystemExit
print('no obstruction in this finite family')
