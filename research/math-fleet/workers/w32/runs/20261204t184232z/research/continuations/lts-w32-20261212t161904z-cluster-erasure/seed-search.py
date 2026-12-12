# Portable reproduction of the local exploratory seed searches.
# Requires sympy. Candidate screening only; the committed JS exact experiment
# verifies the explicitly selected seed factor certificates independently.
from itertools import product
from math import gcd
from sympy import factorint,isprime

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a):return a[0]**2+a[1]**2

def words(xs):
    result=[]
    for s in product((-1,1),repeat=len(xs)):
        a=(1,0)
        for x,t in zip(xs,s):a=mul(a,(x,6*t))
        result.append((s,a))
    return result

def candidates(xs,tight):
    w=words(xs)
    s,a=min((item for item in w if item[1][1]>0),key=lambda item:abs(item[1][1]))
    P=norm(a); out=[]
    for t,z in w:
        if sum(u==v for u,v in zip(s,t))>2:continue
        if any((u+2*v)%3 for u,v in zip(a,z)):continue
        b=tuple((u+2*v)//3 for u,v in zip(a,z));Q=norm(b)
        if Q==P or not b[1] or b[0]<=0 or gcd(*b)!=1:continue
        if tight:
            if 25*((b[0]-a[0])**2+b[1]**2)>=a[0]**2:continue
        elif Q.bit_length()>100:continue
        f=factorint(Q,limit=100000)
        if not all(e==1 and isprime(p) and (not tight or p<2**64) for p,e in f.items()):continue
        out.append((t,b,Q,tuple(f)))
    return a,P,out

def greedy(candidates):
    best=[]
    for key in (lambda c:c[2],lambda c:abs(c[1][1]),lambda c:-c[2],lambda c:-abs(c[1][1]),lambda c:len(c[3])):
        selected=[]
        for c in sorted(candidates,key=key):
            if all(gcd(c[2],d[2])==1 for d in selected):selected.append(c)
        if len(selected)>len(best):best=selected
    return best

def exact(candidates):
    best=[]
    def go(chosen,remaining):
        nonlocal best
        if len(chosen)+len(remaining)<=len(best):return
        if len(chosen)>len(best):best=chosen
        for i,c in enumerate(remaining):go(chosen+[c],[d for d in remaining[i+1:] if gcd(c[2],d[2])==1])
    go([],candidates)
    return best

def run(xs,tight):
    a,P,c=candidates(xs,tight)
    best=exact(c) if tight else greedy(c)
    print(xs,'a',a,'P',P,'candidates',len(c),'best',len(best),flush=True)
    print([(b,Q,f,gcd(Q,P)) for t,b,Q,f in best],flush=True)

if __name__=='__main__':
    for xs in ([25,29,49,55],[29,49,55,59,65],[25,29,49,55,59,65],[49,55,59,65,71,79],[25,49,71,119,145],[29,55,91,179,409],[49,65,91,119,145,179],[25,29,49,55,59,65,71],[25,29,49,55,59,65,71,79]):
        run(xs,False)
    for xs in ([49,55,59,65,71,79,91],[49,55,59,65,71,79,91,119],[55,59,65,71,79,91,119,125],[25,49,65,91,119,145,179],[29,55,71,91,119,145,179],[49,59,71,91,119,145,179,205],[25,29,49,55,59,65,71,79]):
        run(xs,True)
