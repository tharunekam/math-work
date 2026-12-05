from input_sections import *
from section_census import certify
import json,sys
p=None
for n in range(int(sys.argv[1])+1):
    for j,tau in enumerate(T):
        pt=add(p,tau)
        if pt is None:continue
        try:ans=certify(pt[0],3,1,True)
        except ValueError as ex:raise ValueError((n,j,str(ex)))
        print(json.dumps(dict(n=n,torsion=j,**ans),separators=(',',':')),flush=True)
    p=add(p,P)
