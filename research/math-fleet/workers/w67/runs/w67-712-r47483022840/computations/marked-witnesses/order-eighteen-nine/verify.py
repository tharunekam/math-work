"""Exact nonnegative linear combinations of finite induced-subset average inequalities."""
from math import comb
from fractions import Fraction as F
import json
ordinary={7:23,11:102,16:335,17:405}
marked={(15,8):269,(16,8):333,(17,8):404}
duals={
    17:[((0,7,0),F(1,60)),((8,6,1),F(7,8)),((8,7,1),F(3,8)),
        ((9,2,0),F(7,120)),((9,7,0),F(13,120))],
    18:[((8,8,1),F(3,5)),((9,7,1),F(8,15)),((9,8,0),F(1,15))]}
results={}
for n,L in duals.items():
 p=9;r=n-1-p
 def counts(i,j,c):return [comb(i,k)*comb(j,3-k)for k in range(4)]+[c*comb(j,2),c*i*j]
 sizes=counts(p,r,1)
 totals=[F(0)]*6;rhs=F(0)
 for (i,j,c),mult in L:
    assert mult>=0
    cap=marked[i+j+c,i] if c else ordinary[i+j]
    for a,k in enumerate(counts(i,j,c)):totals[a]+=mult*F(k,sizes[a])
    rhs+=mult*cap
 assert totals==[1]*6 and int(rhs)=={17:402,18:483}[n]
 marked[n,p]=int(rhs)
 results[str(n)]={'marked_destinations':p,'multipliers':[[*q,str(a)]for q,a in L],
                 'objective_coefficients':list(map(str,totals)),'rational_bound':str(rhs),'integer_upper':int(rhs)}
print(json.dumps(results,indent=2))
