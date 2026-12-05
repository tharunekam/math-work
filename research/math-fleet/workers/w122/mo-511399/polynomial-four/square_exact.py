from exact import abc,marks
from math import isqrt
import sys,json
f=int(sys.argv[1]); m=int(sys.argv[2]);limit=m*m-1
expected=set()
for k in range(3,isqrt((1+f)*limit-1)+1):
    for x in marks(f,k):
        if 3<=x<=limit and isqrt(x+1)**2==x+1:expected.add((k,x))
found=set(); extras=[]; count=0
for line in sys.stdin:
    k,x=map(int,line.split());count+=1
    _,b,c=abc(f,k);n=(1+b*x)*(1+c*x);root=isqrt(n)
    if root*root!=n:continue
    if x in marks(f,k):found.add((k,x))
    else:extras.append([k,x,isqrt(x+1)*root])
assert expected==found,sorted(expected-found)[:5]
print(json.dumps(dict(family=f,maximum_square_root=m,maximum_input=limit,all_positive_k_from=3,
    survivors=count,recovered_known=len(found),extras=extras),indent=2))
