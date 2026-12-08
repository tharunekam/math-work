from collections import Counter
from math import gcd
import contextlib, io, json, runpy
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path("independent.py")
rows=[]
for ci,c in enumerate(d["centers"]):
    for n in (128,256,512):
        A,B=[sorted(C,key=lambda z:(d["N"](d["D"](z,c)),z))[:n] for C in d["colors"]]
        Z=lambda z:gcd(d["q"],gcd(*z))
        rows.append(dict(centerId=ci,n=n,minZA=min(map(Z,A)),minZB=min(map(Z,B)),
                         primitiveA=sum(Z(z)==1 for z in A),primitiveB=sum(Z(z)==1 for z in B),
                         maxZ=max(map(Z,A+B))))
print(json.dumps(rows,indent=2))
