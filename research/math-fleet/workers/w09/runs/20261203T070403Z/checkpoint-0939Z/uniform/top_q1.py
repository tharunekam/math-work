"""Small g arithmetic for q=1 top merger."""
from fractions import Fraction
from math import comb
import json
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def main():
 minimum=None;checks=0
 for g in range(2,42):
  for u in range(g+1):
   L=g+2*u
   for d in range(2,min(26,L)+1):
    diff=(g-1)**d*C(L,d)-g**(d-1)*((g-u)*C(L-1,d)+u*C(L-3,d))
    assert diff>=0,(g,u,d,diff)
    checks+=1
    if diff:
     z=(Fraction(diff,g**d*C(L,d)),g,u,d)
     minimum=min(z,minimum) if minimum is not None else z
 print(json.dumps({'checks':checks,'minimum_positive_gap':str(minimum[0]),'min_at':list(minimum[1:])},indent=2))
if __name__=='__main__':main()
