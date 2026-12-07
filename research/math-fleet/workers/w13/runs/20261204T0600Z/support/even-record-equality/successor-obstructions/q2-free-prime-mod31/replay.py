from math import gcd, isqrt
import json
W = 720720
M = W * 31
def tau(n):
    return sum(1 if d*d == n else 2 for d in range(1,isqrt(n)+1) if n%d == 0)
cut = 2*tau(M)-3
assert all(2*tau(gcd(j,W)) <= j+2 for j in range(1,cut+1))
bad = {}
for j in range(1,cut+1):
    g = 31*gcd(j,W)
    if 2*tau(g)>j+2 and j%31 not in bad:
        bad[j%31] = [j,g,2*tau(g)]
assert all(j < 2*29**6-2 and M*M < 2*5460**6-j for j,g,l in bad.values())
counts = {}
zero = {}
for t in (19,29):
    counts[t] = [sum((2*pow(5460*p,t-1,31)+2*pow(a,6,31)-2)%31 not in bad for a in range(1,31)) for p in range(1,31)]
    zero[t] = [p for p in range(1,31) if counts[t][p-1]==0]
out = {'cut':cut,'bad':bad,'zero':zero,'counts':counts,'surviving':sum(sum(c) for c in counts.values()),'total':1800}
print(json.dumps(out,separators=(',',':')))
