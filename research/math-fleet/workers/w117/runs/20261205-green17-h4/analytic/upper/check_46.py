"""Exhaustive native check of the stronger 46-cell upper bound using two 23-cell halves."""
from itertools import combinations
import json

def patterns(size):
    out=[]
    def visit(i,left,forbidden,k):
        if k==0:
            out.append(left)
            return
        if 23-i<k:return
        visit(i+1,left,forbidden,k)
        if forbidden>>i&1:return
        more=forbidden
        for j in range(i):
            if left>>j&1:more |= 1<<(2*i-j)
        visit(i+1,left|1<<i,more,k-1)
    visit(0,0,0,size)
    return out

def points(mask):
    return [j for j in range(23) if mask>>j&1]

def crossing(mask,right):
    blocked=0
    for a,b in combinations(points(mask),2):
        j=(23+2*a-b) if right else (2*b-a-23)
        if 0<=j<23:blocked|=1<<j
    return blocked

p8=patterns(8)
p9=patterns(9)
p10=patterns(10)
assert not p10
left9=[(m,crossing(m,False)) for m in p9]
right8=[(m,crossing(m,True)) for m in p8]
right9=[(m,crossing(m,True)) for m in p9]
def valid(l,r,blockedright,blockedleft):
    return not (r&blockedright or l&blockedleft)
def total(rect1,rect2):
    return sum(valid(l,r,x,y) for l,x in rect1 for r,y in rect2)
v98=total(left9,right8)
v99=total(left9,right9)
assert (v98,v99)==(0,0)
witness=None
for l in p8:
    x=crossing(l,False)
    for r,y in right8:
        if valid(l,r,x,y):
            witness=sorted(points(l)+[j+23 for j in points(r)])
            break
    if witness:break
assert len(witness)==16 and all(2*b-a not in witness for a,b in combinations(witness,2))
print(json.dumps({'admissible_8_on_23':len(p8),'admissible_9_on_23':len(p9),'admissible_10_on_23':len(p10),'compatible_9_plus_8':v98,'compatible_9_plus_9':v99,'tested_9_plus_8':len(p8)*len(p9),'tested_9_plus_9':len(p9)**2,'attaining_16_on_46':witness,'consequence':'Six consecutive 46-cell bands occupy the first 276 positions. With the final two canonical cells blue the native upper bound is 96.'},indent=2))
