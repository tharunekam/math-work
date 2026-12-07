"""Exact arithmetic for the compensated hereditary bound and its finite-support gap."""
from fractions import Fraction as F
from math import comb
import json
S=379
previous=None
rows={}
for n in range(17,65537):
 if n>17:S=n*S//(n-3)
 upper=F(S,comb(n,3))
 lower=upper-F(3,n*(n-1))
 if previous:assert previous[0]<lower<=upper<=previous[1]
 previous=(lower,upper)
 if n in [17,64,100,256,4096,65536]:
  rows[n]={'B':S,'lower':str(lower),'upper':str(upper)}
assert F(rows[256]['lower'])>F(5524,10000) and F(rows[256]['upper'])<F(553,1000)
for k in range(1,1001):
 m=100*k
 assert F(1572,10000)/m-(F(1606,1000)+6*k)/m**2>=F(1,1250*k)
print(json.dumps({'endpoints':rows,'all_adjacent_checks':65536-17,'support_checks':1000},indent=2))
