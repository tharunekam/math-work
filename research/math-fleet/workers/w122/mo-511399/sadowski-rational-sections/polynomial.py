from surface import *
import json
found=[];cnt=0
for i in range(9):
    for j in range(-8,9):
        if i==0 and j<0:continue
        H=3*i*i-2*i*j+5*j*j
        if H>32:continue
        r=add(mul(P[0],i),mul(P[2],j))
        for e,tau in enumerate(T):
            cnt+=1
            q=add(r,tau)
            if q is None:continue
            x=q[0]
            if not x or x.denom.degree()==0:
                found.append(dict(i=i,j=j,torsion=e,polynomial=str(x),height_numerator=H))
print(json.dumps(dict(tested=cnt,polynomials=found),indent=2))
