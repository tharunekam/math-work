from math import isqrt
import json
from itertools import product

def fs(p):
 y=504*p*p+1
 return [p,y,252*p*p+1,336*p*p+1,1008*p*p+1,12*p-1,12*p+1,1008*p*p+11,452*y*y+51,452*y*y+49]
# Rows of vanishing polynomials by prime. The first five entries are P,Y,R,A165,B165,
# then A9205,B9205,C9205,N-1,N-3.
roots={str(l):{str(p):[i for i,x in enumerate(fs(p)) if x%l==0] for p in range(1,l) if any(x%l==0 for x in fs(p))} for l in [5,7,11,113,173,179]}
# Check exact simultaneous roots for relevant forms, not unrelated residues.
assert all(len(set(v)&{3,4,5,6,7})<=1 for v in roots['113'].values())
assert {p for p in range(1,5) if fs(p)[3]%5==0}=={2,3}
assert fs(3)[5]%5==0 and fs(2)[6]%5==0
# exact valuation one at both, or lift either only.
lifts={str(p):[(q,fs(q)[3]%25==0,fs(q)[5 if p==3 else 6]%25==0) for q in range(p,25,5)] for p in [2,3]}
for p,rows in lifts.items():
 assert sorted((int(a),int(b)) for _,a,b in rows)==[(0,0)]*3+[(0,1),(1,0)]
# Cube exceptional equations (X-1)|C for prime parameter P>113.
cube={}
for C in [336,1008]:
 rows=[]
 for d in range(1,C+1):
  if C%d:continue
  z=(d+1)**3-1
  if z%C==0:
   q=z//C
   if isqrt(q)**2==q: rows.append([d,isqrt(q)])
 assert all(p<=113 for _,p in rows)
 cube[str(C)]=rows
small=[(a,b,c) for a in range(1,5) for b in range(1,5) for c in range(4) if 8*(a+1)*(b+1)*(c+2)<=167]
large=[(a,b,c) for a in range(1,1151) for b in range(1,1150//(a+1)) for c in range(1,1150//((a+1)*(b+1))) if (a+1)*(b+1)*(c+1)<=1150]
assert len(small)==13 and len(large)==13614
# side weights: shift165 11=2; shift9205 5=2, 7=1 or2, 113=1 or3; branch=2.
# Extra semiprime factor side=2, only allowed at minimal small tuple.
allpairs=allowed=weighted=semipairs=semiweighted=0
per=[]
for a,b,c in small:
 k=w=0
 for x,y,z in large:
  if a>1 and x>1 or c>0 and z>1: continue
  k+=1
  w+=8*(1 if y==1 else 2)*(1 if z==1 else 3)
 allpairs+=len(large);allowed+=k;weighted+=w
 if (a,b,c)==(1,1,0): semipairs=k;semiweighted=2*w
 per.append([a,b,c,k,w])
# Extra semiprime selected roots avoid all other forms.
extra=[]
for l,p,i in [(173,15,3),(179,52,4)]:
 v=fs(p);assert [j for j,x in enumerate(v) if x%l==0]==[i]
 assert v[i]%(l*l)!=0
 extra.append([l,p,i])
base=[]
for l,p in [(2,1),(3,1),(7,1),(11,3),(11,5),(13,3),(17,1),(17,4),(19,1),(113,38),(113,66),(113,47),(113,8),(113,1)]:
 v=fs(p);base.append([l,p,[i for i,x in enumerate(v) if x%l==0]])
# validate all normalized forms at fixed prime choices
for l,p,must in [(2,1,[]),(3,1,[9]),(7,1,[]),(11,3,[3]),(11,5,[4]),(13,3,[1]),(17,1,[]),(17,4,[]),(19,1,[]),(113,38,[4]),(113,66,[5]),(113,47,[6]),(113,8,[7]),(113,1,[])]:
 assert [i for i,x in enumerate(fs(p)) if x%l==0]==must,(l,p,must,fs(p))
print(json.dumps({'cube_square_parameters':cube,'five_lifts':lifts,'profile_rows':per,'all_pairs':allpairs,'compatible_pairs':allowed,'excluded_pairs':allpairs-allowed,'weighted_prime_cases':weighted,'semiprime_core_pairs':semipairs,'weighted_semiprime_cases':semiweighted,'total_weighted':weighted+semiweighted,'extra':extra,'base':base},separators=(',',':')))
# Additional lifting and irreducibility checks.
for p, i in [(3,5),(4,6)]:
 assert [j for j,x in enumerate(fs(p)) if x%7==0]==[i]
for p,i in [(2,6),(3,5)]:
 assert [j for j,x in enumerate(fs(p)) if x%5==0]==[3,i]
assert fs(3)[1]%169!=0 and fs(1)[9]%9!=0
assert [(fs(p)[8]+1)%17 for p in [1,4]]==[13,15]
for p,l in [(1,8),(1,9),(2,5),(3,7),(3,11),(5,11),(3,13)]:
 assert (fs(p)[8]+1)%l==0
# monic quartic x^4 + a*x^2 + b over F_l; test linear and quadratic factors.
for l,a,b in [(19,4,10),(5,3,3)]:
 assert all((x**4+a*x*x+b)%l for x in range(l))
 assert not any((v+w-u*u-a)%l==0 and u*(w-v)%l==0 and (v*w-b)%l==0 for u in range(l) for v in range(l) for w in range(l))
