"""Unbounded-index necessary conditions from numerical reductions of a rational identity."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations,product
from math import gcd
import numpy as np
from sympy import primerange

from moving_1416_genus import addition,multiply,seed


MODULI=(5,7,8,9,11,13,17,19,23,29,31,37,41,43,47,49,53,59,61,67,71,73,79)


def test(H, coefficient_bound, classes):
    local={}
    for m in MODULI:
        grid=np.indices((m,m,m),dtype=np.int32).reshape(3,-1)
        local[m]={'vectors':grid,'records':0,'primes':set()}
    for p0 in primerange(7,H+1):
        p=int(p0)
        if p%3!=1:continue
        orders={}
        for t in range(p):
            S=seed(t,p)
            if S is None:continue
            P,Q,_,K,D=S
            chi=pow(16*D*D,(p-1)//6,p)
            if chi not in orders:
                B=16*D*D%p
                orders[chi]=p+1+sum(0 if (r:=(x**3+B)%p)==0 else (1 if pow(r,(p-1)//2,p)==1 else -1) for x in range(p))
            N=orders[chi]
            for m in MODULI:
                if N%m!=0:continue
                if not all(multiply(z,m,p) is None for z in K):continue
                # Only employ cyclic subgroup charts of exact order m. Omission
                # weakens the obstruction because every retained chart is necessary.
                for J in [*K,addition(K[0],K[1],p),addition(K[0],K[2],p),addition(K[1],K[2],p)]:
                    qs=[None]
                    for j in range(1,m):qs.append(addition(qs[-1],J,p))
                    if len(set(qs))!=m or any(z not in qs for z in K):continue
                    logs=[qs.index(z) for z in K]
                    allow=[]
                    for z in qs:
                        R=addition(P,z,p)
                        if R is None or R[1]==P[1]: allow.append(True)
                        else:
                            f=(R[1]-P[1])*pow(Q[1]-P[1],-1,p)%p
                            allow.append(pow(f,(p-1)//3,p)==1)
                    info=local[m]
                    v=info['vectors']
                    ok=np.asarray(allow)[(logs[0]*v[0]+logs[1]*v[1]+logs[2]*v[2])%m]
                    info['vectors']=v[:,ok]
                    info['primes'].add(p);info['records']+=1
                    break
                else:
                    # Noncyclic reductions, including points of order dividing m.
                    info=local[m]; v=info['vectors']
                    qs=[[multiply(z,j,p) for j in range(m)] for z in K]
                    pairs=[addition(P,addition(a,b,p),p) for a in qs[0] for b in qs[1]]
                    unique=list(dict.fromkeys(pairs))
                    lookup={q:i for i,q in enumerate(unique)}
                    ids=np.array([lookup[q] for q in pairs],dtype=np.int32)
                    allowed=np.zeros((len(unique),m),dtype=bool)
                    den=pow(Q[1]-P[1],-1,p)
                    for i,q in enumerate(unique):
                        for j,r in enumerate(qs[2]):
                            val=addition(q,r,p)
                            allowed[i,j]=(val is None or val[1]==P[1] or pow((val[1]-P[1])*den%p,(p-1)//3,p)==1)
                    info['vectors']=v[:,allowed[ids[m*v[0]+v[1]],v[2]]]
                    info['primes'].add(p);info['records']+=1
    marked=[]
    for m,res in local.items():
        if not res['records']:continue
        V=res['vectors'];sz=V.shape[1]
        ans={tuple(map(int,r)) for r in V.T}
        controls={(0,0,0),(1,0,0),(0,1,0)}
        assert controls<=ans
        print('modulus',m,'values',res['records'],'rational primes',sorted(res['primes']),
              'residue vectors left',sz,'out of',m**3,'only controls',sz==3,flush=True)
        if sz<=15:print(' classes',sorted(ans))
        marked.append((m,ans))
    # Use only groups whose modulus is coprime to every previously selected one.
    # The CRT then makes the product of local fractions exact for these tests.
    from fractions import Fraction
    rho=Fraction(1);M=1
    for m,ans in sorted(marked,key=lambda group:Fraction(len(group[1]),group[0]**3)):
        if gcd(m,M)==1:
            M*=m;rho*=Fraction(len(ans),m**3)
    if classes is not None:
        with open(classes,'w') as f:
            selected=[];base=1
            for m,a in sorted(marked,key=lambda group:Fraction(len(group[1]),group[0]**3)):
                if gcd(base,m)==1:
                    base*=m;selected.append((m,a))
            for m,a in selected:
                print(m,len(a),file=f)
                for row in sorted(a): print(*row,file=f)
    print('CRT period',M,'survivor upper density',rho,'numeric',float(rho))
    print('coefficient cube controls through',coefficient_bound,flush=True)
    # start with the most selective modular condition and lift to the requested box
    m,ans=min(marked,key=lambda group:Fraction(len(group[1]),group[0]**3))
    H=coefficient_bound; survivors=[]
    for row in ans:
        vals=[range(-H+(e+H)%m,H+1,m) for e in row]
        for r in product(*vals):
            if all(tuple(x%k for x in r) in a for k,a in marked):
                survivors.append(r)
    print('survivors in exact box',len(survivors),sorted(survivors) if len(survivors)<100 else '')


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('prime_bound',type=int);ap.add_argument('coefficient_bound',type=int);ap.add_argument('--classes')
    args=ap.parse_args();test(args.prime_bound,args.coefficient_bound,args.classes)
