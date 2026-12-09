import json
from math import isqrt
from collections import Counter
K=1008
cube=[]
for d in range(2,K+1):
    if K%d: continue
    x=(d-1)**3+1
    if x%K==0 and isqrt(x//K)**2==x//K: cube.append(d)
assert not cube
small=[(a,b,c) for a in range(1,42) for b in range(1,42) for c in range(42) if 8*(a+1)*(b+1)*(c+2)<=167]
# Prior profiles include extra 7,113 in fixed 791. y,z>=1.
large=[(x,y,z) for x in range(1,288) for y in range(1,288) for z in range(1,1150//((x+1)*(y+1))) if (x+1)*(y+1)*(z+1)<=1150]
assert len(small)==13 and len(large)==13614
old=Counter()
for a,b,c in small:
    for x,y,z in large:
        if min(a,x)==1 and (c==0 or z==1):
            old[c==0 and z==1]+=1
assert sum(old.values())==75494
new=[(a,b,c) for a in range(266) for b in range(134) for c in range(134) if (a+2)*(b+1)*(c+1)<=267]
counts=Counter()
for a,b,c in new:
    t=(a+2)*(b+1)*(c+1)
    counts[(int(b>0),int(a>0),int(t>=134))]+=1
joint=sum(n*(old[True] if a else sum(old.values())) for (b,a,h),n in counts.items())
raw=len(new)*sum(old.values())
# all selected prime roots, including the new forms; index order in README
forms=lambda p:[p,504*p*p+1,252*p*p+1,336*p*p+1,1008*p*p+1,12*p-1,12*p+1,1008*p*p+11,452*(504*p*p+1)**2+51,452*(504*p*p+1)**2+49,1008*p*p-1,1008*p*p+5]
roots=[(2,1,[]),(3,1,[9]),(5,2,[3,6]),(5,3,[3,5]),(7,1,[]),(7,3,[5]),(7,4,[6]),(11,3,[3]),(11,5,[4]),(13,3,[1]),(17,1,[]),(17,4,[11]),(19,1,[10]),(19,2,[]),(23,3,[]),(113,1,[]),(113,5,[10]),(113,38,[4]),(113,66,[5]),(113,47,[6]),(113,8,[7])]
for q,p,z in roots:
    assert [i for i,f in enumerate(forms(p)) if f%q==0]==z
# Every new root is simple, and base units and wheel residues are exact.
assert (504*3**2+1)%13==0 and (504*3**2+1)%169!=0
assert forms(1)[9]%3==0 and forms(1)[9]%9!=0
for q,p,i in [(17,4,11),(19,1,10),(113,5,10)]: assert (2016*p)%q!=0
# Cube residue restrictions: A=7 mod8, B=5 mod8; 113,17 are 1 mod8, 19 is 3 mod8.
assert all(7!=(pow(19,c,8)*s)%8 for c in range(2) for s in [0,1,4])
assert 5 not in [0,1,4]
assert [a for a in range(6) if any((pow(113,a,9)*z)%9==8 for z in [0,1,8])]==[0,3]
assert [c for c in range(6) if any((pow(19,c,7)*z)%7==6 for z in [0,1,6])]==[0,3]
assert all((pow(17,b,9)*z)%9!=5 for b in range(2) for z in [0,1,8])
# Exact irreducibility certificates for quartics retained in the local construction.
def quartic(q,a,b):
    return not any((x**4+a*x*x+b)%q==0 for x in range(q)) and not any((v+w-u*u-a)%q==0 and u*(w-v)%q==0 and (v*w-b)%q==0 for u in range(q) for v in range(q) for w in range(q))
assert quartic(19,4,10) and quartic(5,3,3)
print(json.dumps({'cube_candidates':cube,'old_pairs':sum(old.values()),'old_pairs_no_extra_113':old[True],'new_profiles':len(new),'by_branch_extra113_prime_forced':[[*k,v] for k,v in sorted(counts.items())],'raw_joint':raw,'compatible_joint':joint,'excluded_joint':raw-joint,'root_checks':len(roots)},sort_keys=True,separators=(',',':')))
