"""Exhaustive classification on even rows when the column (3,1) is unavailable."""
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm

F = [0, 1]
for _ in range(200):
    F.append(sum(F[-2:]))
A = [2,4,5,8,10,11,13,16]
B = [7,23,25,26,29,32,35,37,40]

@lru_cache(None)
def factors(d):
    f = []
    i = 2
    while i*i <= d:
        if d % i == 0:
            f.append(i)
            while d % i == 0: d //= i
        i += 1 if i == 2 else 2
    if d > 1: f.append(d)
    return tuple(f)

def allowed(p, a):
    return p != 2 and (p != 3 or a % 3 == 0)

def check_seed(indices):
    squares = [F[t]**2 for t in indices]
    def visit(i, groups):
        if i == len(squares):
            options = [factors(d) if d else (-j-1,) for j,(a,d) in enumerate(groups)]
            def assign(j, used):
                return j == len(options) or any(assign(j + 1, used | {p})
                   for p in options[j] if p not in used and (p < 0 or allowed(p, groups[j][0])))
            return assign(0, set())
        x = squares[i]
        for j,(a,d) in enumerate(groups):
            v = gcd(d, abs(x-a))
            while v % 2 == 0: v //= 2
            if a % 3:
                while v % 3 == 0: v //= 3
            if v > 1 and visit(i+1, groups[:j]+[(a,v)]+groups[j+1:]): return True
        return len(groups)<3 and visit(i+1, groups+[(x,0)])
    assert not visit(0, [])

for seed in (A,B): check_seed(seed)
columns = sorted({(p,F[i]**2 % p) for i in A for j in B
                  for d in (abs(F[i]-F[j]), F[i]+F[j]) for p in factors(d)
                  if allowed(p,F[i]**2)})
assert len(columns)==184 and len({p for p,r in columns})==103
def covers(last):
    shifts = [F[t]**2 for t in range(2,last+1) if t%3]
    hits = {col:sum(1<<i for i,v in enumerate(shifts) if v%col[0]==col[1]) for col in columns}
    choices = [sorted(c for c in columns if hits[c]>>i&1) for i in range(len(shifts))]
    found = set()
    def rec(left,mask,selected):
        if not mask: found.add(tuple(sorted(selected))); return
        if not left: return
        i = min((i for i in range(len(shifts)) if mask>>i&1),key=lambda j:len(choices[j]))
        for col in choices[i]:
            if any(p==col[0] for p,r in selected): continue
            rec(left-1,mask & ~hits[col],selected+(col,))
    rec(4, (1<<len(shifts))-1, ())
    return found
result = covers(40)
assert len(result)==4 and len(covers(39)-result)>0
rows = []
for C in result:
    m,a,T = 2,0,3
    for p,r in C:
        while a%p!=r: a+=m
        m*=p
        x,y,t=0,1,0
        while True:
            x,y,t = y,(x+y)%p,t+1
            if (x,y)==(0,1): break
        T=lcm(T,t)
    x,y=0,1
    for t in range(T):
        v=(a-x*x)%m
        assert gcd(v,m)>1 and v not in (2,*(p for p,r in C))
        x,y=y,(x+y)%m
    assert (x,y)==(0,1)
    rows.append((a,m,T))
assert sorted(rows)==[(41394,275110,120),(42054,208010,60),(100024,139810,120),(108494,208010,60)]
print('Four and only four covers under (3,1) exclusion:', sorted(rows))
