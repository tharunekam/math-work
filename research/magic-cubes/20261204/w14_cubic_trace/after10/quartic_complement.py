"""Candidate primitive degrees from the two oriented CM Frobenius actions."""
from math import gcd
from itertools import permutations
units=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)]
def times(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d
for p,x in [(7,(1,3)),(13,(1,4))]:
    a,b=x;assert a*a-a*b+b*b==p
    vals=[]
    for u in units:
        c,d=times(u,(a-b,-b));vals.append(gcd(a-c,b-d))
    print("p",p,"integer contents",vals)
    if p==7:bound7=vals
    else:bound13=vals
def away(n,p):
    while n%p==0:n//=p
    return n
# The p=7 test confines the prime-to-7 part to <=5. The p=13 test then applies to all of n.
ns=[n for n in range(1,max(bound13)+1) if any(v%away(n,7)==0 for v in bound7) and any(v%n==0 for v in bound13)]
print("all n surviving Frobenius",ns)
assert ns==[1,2,3,4,5,7]
