"""Structured generator sequences, checked by reconstruction of every pair sum."""
from gaussian_codes import cube,support
from math import prod
import json
for tag,generator,stop in [
    ("dyadic exponents",lambda j:(2**(2**j),1),6),
    ("dyadic coefficients",lambda j:(2**(j+1),1),8),
    ("arithmetic coefficients",lambda j:(2*j+2,1),8),
    ("near-real",lambda j:(16+2*j,1),8),
    ("successive ratios",lambda j:((2*j+2)*(2*j+4)+1,-2),8),
    ("powers one Gaussian direction",None,6),
]:
    z=[]
    power=(2,1)
    for j in range(stop):
        if generator: z.append(generator(j))
        else:
            z.append(power);a,b=power;power=(a*a-b*b,2*a*b)
        if len(z)<3:continue
        tr,edges=cube(z)
        if tr is None:
            print(json.dumps(dict(family=tag,d=len(z),distinctFullCube=False)),flush=True);continue
        print(json.dumps(dict(family=tag,d=len(z),n=len(tr),support=len(support(edges,range(len(tr)))),maxTrace=max(map(abs,tr)),bases=z)),flush=True)
