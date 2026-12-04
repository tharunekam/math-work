"""Count all ordered labelled covers by their two branch permutations."""
from itertools import permutations, product
from math import factorial, gcd

def cycles(p):
    seen=set()
    cc=[]
    for i in range(len(p)):
        if i not in seen:
            acc=[]
            while i not in seen:
                acc.append(i)
                seen.add(i)
                i=p[i]
            cc.append(tuple(acc))
    return cc

def count(n,inf,left,right):
    full=range(n)
    permutations_with={}
    for p in permutations(full):
        t=tuple(sorted(map(len,cycles(p))))
        if t in (left,right):
            permutations_with.setdefault(t,[]).append(p)
    passport=connected=0
    for p in permutations_with.get(left,[]):
        for q in permutations_with.get(right,[]):
            if tuple(sorted(map(len,cycles(tuple(q[i] for i in p)))))!=inf:continue
            passport+=1
            stack=[0]
            reached={0}
            while stack:
                s=stack.pop()
                for k in (p[s],q[s]):
                    if k not in reached:
                        reached.add(k)
                        stack.append(k)
            connected+=len(reached)==n
    assert connected%factorial(n)==0
    return passport,connected,connected//factorial(n)

degrees=[1,2,3,4,5,7]
for n in degrees:
    prof=[[tuple(sorted([1]*e+[2]*d+[3]*t)) for d,t in product(range(5),range(3)) if e+2*d+3*t==n] for e in [1,0]]
    passports=[(c,a,b) for c in prof[0] for a in prof[1] for b in prof[1] if (c+a+b).count(2)==4]
    print('degree',n,'passports',passports)
    for c,a,b in passports:print('labelled pairs, transitive pairs, unlabelled connected covers',count(n,c,a,b))

def norm(a):return a[0]**2-a[0]*a[1]+a[1]**2
def bar(a):return a[0]-a[1],-a[1]
def times(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
Z=list(product(range(-10,11),repeat=2))
units=[z for z in Z if norm(z)==1]
for p in [7,13]:
    pis=[z for z in Z if norm(z)==p]
    all_contents=[]
    for pi in pis:
        t=[times(z,bar(pi)) for z in units]
        all_contents.append(tuple(sorted(gcd(pi[0]-z[0],pi[1]-z[1]) for z in t)))
    assert len(set(all_contents))==1
    print('p',p,'all norm-p elements',len(pis),'content multiset',all_contents[0])
