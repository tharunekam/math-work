from math import isqrt
p=67567;e=4324321;W=360360
minus=[3,5,7,11,13,17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,103,109]
plus=[193,449,577,3457,4993,7489,12097,28289,29569,103681,138241,209089,270337,285121,329473,362561,576577,604801,652609,950401,960961,2223937,3089857]
def prime(q):return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
assert prime(p) and prime(e)
assert e%W==1 and pow(p,e,W)==p%W and (16*pow(p,e,W)+5*(e+1)-2)%W==0
assert 16*p < 5*(e+1)-2
for s,qs in [(-1,minus),(1,plus)]:
    assert len(set(qs+[2,p]))==25
    assert all(prime(q) and (pow(p,e-1,q)+s)%q==0 for q in qs)
print('p,e prime; exact wheel residue 0; predecessor and successor within endpoint')
print('25 distinct prime factors each; tau lower',2**25,'predecessor budget',5*(e+1)+16*p,'successor budget',5*(e+1)-16*p)
print('all 46 exact congruences and primality certificates passed')
