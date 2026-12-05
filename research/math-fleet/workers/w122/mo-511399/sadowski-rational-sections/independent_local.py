"""Two specializations, checked independently by local Kummer image cardinality."""
from math import prod, isqrt
from operator import xor
from functools import reduce
from itertools import combinations, product
import json

def primes(n):
    ans=set()
    p=2
    n=abs(n)
    while p*p<=n:
        while n%p==0:
            ans.add(p);n//=p
        p+=1
    if n>1: ans.add(n)
    return ans

def code(n,p):
    assert n
    k=0
    while n%p==0: k^=1;n//=p
    if p==2:
        a=n%8
        return k+2*int(a in (3,7))+4*int(a in (5,7))
    return k+2*int(pow(n%p,(p-1)//2,p)==p-1)

def local(roots,p):
    # General local index [E(Qp):2E(Qp)] is 4 for p odd, 8 for p=2.
    # Exhibit that many distinct classes by actual local points or branch specializations.
    bits=3 if p==2 else 2
    want=8 if p==2 else 4
    seen={0};basis=[]
    def consider(nums,tag):
        cs=[code(z,p) for z in nums]
        if reduce(xor,cs):return
        c=cs[0]+(cs[1]<<bits)
        if c not in seen:
            seen.update({s^c for s in seen});basis.append({'sample':tag,'image':c})
    for i,e in enumerate(roots):
        dif=[e-d for d in roots];dif[i]=prod(d for j,d in enumerate(dif) if j!=i)
        consider(dif,'2-torsion '+str(i))
    if p==2:
        for u in (1,3,5,7):consider([u-4*e for e in roots],str(u)+'/4')
    for k in range(12):
        if len(seen)>=want:break
        for base in (0,*roots):
            for j in range(1,min(73,p+12)):
                for sign in (-1,1):
                    w=base+sign*j*p**k
                    if w not in roots:
                        consider([w-e for e in roots],str(w))
                    if len(seen)>=want: break
                if len(seen)>=want: break
            if len(seen)>=want:break
    assert len(seen)==want,(roots,p,seen)
    return seen,basis,bits

def products(ss):
    a=[(1, frozenset())]
    for p in sorted(ss):a.extend([(x*p,z|{p}) for x,z in list(a)])
    return a

def verify(n,D):
    b=12*n+7;c=12*n*n+19*n+8
    roots=[-D*b,-D*c,-D*b*c]
    assert roots==sorted(roots,reverse=True)
    supports=[primes(prod(e-d for d in roots if d!=e)) for e in roots]
    ps=sorted(set.union(*supports))
    # The real Kummer image has equal signs for the first and second coordinates.
    possible=[(sg*x,sg*y) for x,s in products(supports[0]) for y,u in products(supports[1])
              if s^u<=supports[2] for sg in (1,-1)]
    slots=[]
    for p in ps:
        image,basis,bits=local(roots,p)
        possible=[(x,y) for x,y in possible if code(x,p)+(code(y,p)<<bits) in image]
        slots.append({'prime':p,'basis':basis,'remaining':len(possible)})
    assert len(possible)&(len(possible)-1)==0
    return {'t':n,'twist_scalar':D,'roots':roots,'local_conditions':slots,'global_candidates':possible,
            'rank_upper_bound':len(possible).bit_length()-1-2}
out=[verify(10,1),verify(9,33*9**2+46*9+17)]
assert [r['rank_upper_bound'] for r in out]==[2,1]
print(json.dumps(out,indent=2))
