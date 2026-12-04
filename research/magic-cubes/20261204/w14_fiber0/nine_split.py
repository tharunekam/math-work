from local_ternary import conditions,change,lat,I,S,gcd,reduce
from itertools import product
import sys
for line in sys.stdin:
 t,m,n,*c=map(int,line.split()); opt=[]
 for p in (7,31,61,193,1063,3331,4483):
  lines,why=conditions(c,p,True)
  if why=='split':opt.append([(p,r) for r in lines])
 for tag,choices in enumerate(product(*opt)):
  V=I
  for p,r in choices:V=lat(V,[r],p)
  cc=change(c,V);g=reduce(gcd,cc)
  print(tag,m,n,*[int(k//g) for k in cc])
  print(tag,m,n,*(v for row in V for v in row),file=sys.stderr)
