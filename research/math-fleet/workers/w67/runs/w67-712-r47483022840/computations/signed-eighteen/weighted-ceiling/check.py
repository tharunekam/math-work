"""Check the post-455 integral recurrence and the finite-colour correction."""
from fractions import Fraction as F
from math import comb
import json
b=455;rows={}
for n in range(18,4097):
 if n>18:b,rem=divmod(n*b,n-3)
 if n in (18,24,26,64,177,256,1024,4096):rows[n]={'signed_bound':b,'normalized':str(F(b,comb(n,3)))}
assert rows[26]['normalized']=='111/200'
assert F(rows[177]['normalized'])<F(21,38)
assert F(rows[4096]['normalized'])==F(1264840349,2288971776)<F(21,38)<F(5,9)
assert F(33,200*80)-F(6,80**2)==F(9,8000)
print(json.dumps(rows,indent=2))
