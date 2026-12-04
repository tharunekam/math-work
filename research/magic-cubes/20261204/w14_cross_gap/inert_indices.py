from pathlib import Path
from itertools import permutations
from math import prod
import sys
from sympy import primerange
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'w14_fixed_columns'))
from sieve import finite

def normalize(v,q):
    pos=next(x for x in v if x%q)
    return tuple(x*pow(pos,-1,q)%q for x in v)

def images(v,q):
    assert all(n%q for n in v) and q%3==2
    lowers=finite(q)
    out=set()
    for t in range(q+1):
        vals=[int(lowers[t*n%(q+1)]) for n in v]
        if -1 in vals:
            vals=[pow(n,-1,q) if a==-1 else 0 for n,a in zip(v,vals)]
        elif not any(vals):
            vals=[n%q for n in v]
        out.add(normalize(vals,q))
    return out

if __name__=='__main__':
    a=(-8,1,2);b=(9,1,-3)
    for c in permutations(b):
        options=[]
        for q in primerange(5,500):
            if q%3!=2 or prod(a+c)%q==0:continue
            S=images(a,q);T=images(c,q)
            if S.isdisjoint(T):
                options.append((q,q*(q+1),len(S),len(T)))
                if len(options)==4:break
        print('marked orders',a,c,'inert certificates (prime,modulus,image counts)',options)
