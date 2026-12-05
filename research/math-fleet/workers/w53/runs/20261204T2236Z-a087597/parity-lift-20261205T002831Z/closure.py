from math import lcm

def factors(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0:
            f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=1
    return f

def vp(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e

def data(p):
    o=p-1
    for r in factors(o):
        while o%r==0 and pow(10,o//r,p)==1: o//=r
    e=1
    while pow(10,o,p**(e+1))==1: e+=1
    return o,e

# Exhaustive seed list supplied by wieferich.out.
P={3,487,56598313}
while True:
    Q=P|{r for p in P for r in factors(data(p)[0]) if r not in (2,5)}
    if Q==P: break
    P=Q
primes=sorted(P,reverse=True); info={p:data(p) for p in primes}
print('closure and (order, valuation):',info)
rows=[]
def visit(i,q,H,chosen):
    if i==len(primes):
        if q>1 and H%2==0: rows.append((q,H,chosen))
        return
    p=primes[i]; o,e=info[p]
    for k in range((e+vp(H,p))//2+1):
        visit(i+1,q*p**k,lcm(H,o) if k else H,chosen+[(p,k)] if k else chosen)
visit(0,1,1,[])
print('alternating parity necessary candidates:',len(rows))
# If all local orders have the same 2-valuation at least 2,
# the even step H/2 is -1 in every local factor.
remain=[(q,H,c) for q,H,c in rows if q>100000 and not (vp(H,2)>=2 and all(vp(info[p][0],2)==vp(H,2) for p,e in c))]
print('after earlier small-q exclusion and even-step complement:',len(remain))
print('min q:',min(q for q,H,c in remain),'max q:',max(q for q,H,c in remain))
print('largest prime factors:',sorted({c[0][0] for q,H,c in remain}))
