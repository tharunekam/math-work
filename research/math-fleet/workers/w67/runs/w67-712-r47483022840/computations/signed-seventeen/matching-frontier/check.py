from fractions import Fraction
from math import comb
import json
bound=379
rows={}
for n in range(17,65537):
    if n>17:bound=n*bound//(n-3)
    if n in (17,18,19,24,26,64,177,256,1024,4096,65536):
        rows[n]={'ceiling':bound,'signed_density':str(Fraction(bound,comb(n,3)))}
print(json.dumps(rows,indent=2))
