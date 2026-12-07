"""Original graph identities and rational bounds for the three-guard slab."""
from fractions import Fraction as F
from pathlib import Path
import json,sys
import numpy as np
g=json.loads((Path(sys.argv[1])/'original.json').read_bytes())
A=np.array([[v>>j&1 for j in range(16)]for v in g['G']],dtype=int)
V=np.array(g['V'],dtype=np.int64); W=V.sum(1)
X=[9,11,14];Y=[13];Z=[6,7];T=[8,12,15];L=[0,1,2];B=[3,4,5];H=L+B+[10]
I=X+Y;J=X+Z;K=Z+T
for i,S in [(15,I),(10,J),(13,K)]: assert set(np.flatnonzero(A[i]))==set(S)
for U in (I,J,K,L,B):assert np.max(A[np.ix_(U,U)])==0
assert np.max(A[np.ix_(Y,H)])==0 and np.all(A[np.ix_(Y,Z+T)])
assert np.all(A[10,X]) and not np.any(A[10,H])
assert not np.trace(A@A@A)
ind=V[:,I].sum(1);twiceR=W-2*ind
assert np.all(5*twiceR>=W) and np.all(2*V[:,L].sum(1)<=twiceR) and np.all(2*V[:,B].sum(1)<=twiceR)
assert np.all(5*V[:,13]>=2*W-5*twiceR)
guard=np.concatenate((np.eye(16,dtype=int),g['rows']))
assert np.array_equal(ind-V[:,J].sum(1),V@guard[26]) and np.array_equal(ind-V[:,K].sum(1),V@guard[36])
b=F(1,175); e=F(1,35000); r=F(1,10); s=F(1,5); bound=F(1,50)
assert (s-9*e)*(r+2*e)<=bound-e/2 and s-10*e>r+2*e
assert (s-4*e)*(r+2*e)<=bound
xt=(s+2*e)/r*((r+2*e)*(s+e)-bound)
xh=2*((r+e)*(s+e)-bound)
mult=F(26,5); pivot=(xt+xh/20)/(s-4*e)
assert 0<=pivot<mult*e
assert (r+2*e)*(s+e)-b*b<bound and 104*e<b<r
assert r>104*e and 20*mult==104
third=(r+2*e)*(s+2*e+mult*e)-b*b
assert third<bound and np.all(A[10,Z]) and not np.any(A[10,T+Y])
masses=[s-4*e-3*b,s-5*e-3*b,s-2*e,s-3*e-2*b,s-6*b]
assert min(masses)==F(29,175)>F(19,115)
print(json.dumps(dict(maximum_guard_shortfall=str(e),heavy_site_threshold=str(b),
                      minimum_core_class=str(min(masses)),weighted_pivot_bound=str(pivot),
                      first_missing_edge_upper=str((r+2*e)*(s+e)-b*b),
                      third_missing_edge_upper=str(third),
                      original_guard_inequalities_checked_on=len(V)),indent=2))
