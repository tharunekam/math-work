"""Independently check the eight-square four-prime obstruction."""
from math import gcd
from functools import reduce

indices=(2,4,5,8,10,11,13,16)
fib=[0,1]
for _ in range(16): fib.append(fib[-1]+fib[-2])
x=[fib[i]**2 for i in indices]
assert x==[1,9,25,441,3025,7921,54289,974169]
counts=[0,0]
seen=[]
def visit(groups,i):
    if i<len(x):
        for j in range(min(3,len(groups)+1)):
            new=[group[:] for group in groups]
            if j==len(new): new.append([i])
            else: new[j].append(i)
            visit(new,i+1)
        return
    counts[0]+=1
    ds=[]
    for group in groups:
        a=x[group[0]]
        d=reduce(gcd,(abs(x[h]-a) for h in group),0)
        if d:
            while d%2==0: d//=2
            if a%3==1:
                while d%3==0: d//=3
        ds.append(d)
    if 1 in ds: return
    counts[1]+=1
    seen.append(sorted(ds))
visit([[0]],1)
assert counts==[1094,2]
assert sorted(seen)==[[5,55,125],[7,7,27]]
print("All 1094 partitions checked; two exceptional assignments force the same odd prime twice.")
