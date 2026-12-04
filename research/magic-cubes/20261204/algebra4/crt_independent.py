"""Regenerate the nine strictly necessary local conditions with independent Jacobian arithmetic."""
from math import prod
from itertools import product
import numpy as np
from function_field_verify import seed,jadd,jmul,affine,neg,O

records={8:[157,193,601],9:[73,271,307,523,577,613,757,919,991],11:[331,397],13:[547],17:[919],49:[127,139,157,163,409,421,463,541,547,607,967],67:[],73:[],79:[]}
from pathlib import Path
import re
for row in (Path(__file__).resolve().parent.parent/'highrank_next/moving_1416_periods1000.log').read_text().splitlines():
    hit=re.match(r'modulus (\d+) .*rational primes \[([0-9, ]+)\]',row)
    if hit and int(hit[1]) in records:
        records[int(hit[1])]=[int(n) for n in hit[2].split(', ')]
controls={(0,0,0),(0,1,0),(1,0,0)}

def multiples(G,m,p):
    ret=[O]
    for _ in range(1,m):ret.append(jadd(ret[-1],G,p))
    return ret

def certify(m,primes):
    V=np.indices((m,m,m),dtype=np.int32).reshape(3,-1)
    used=[]
    for p in primes:
        for u in range(1,p):
            S=seed(p,u)
            if S is None:continue
            (P,Q,R),D=S
            K=[jadd(q,neg(P,p),p) for q in (Q,R)]+[jmul(3,P,p)]
            if any(jmul(m,q,p)[2] for q in K):continue
            A,B,C=[multiples(q,m,p) for q in K]
            # Compact the first two residues to equal finite points before adding the third.
            abs_= [jadd(P,jadd(x,y,p),p) for x in A for y in B]
            pointid={};ids=[];reps=[]
            for J in abs_:
                Z=affine(J,p)
                if Z not in pointid:
                    pointid[Z]=len(reps);reps.append(J)
                ids.append(pointid[Z])
            ok=np.ones((len(reps),m),np.bool_)
            den=pow(Q[1]-P[1],-1,p)
            for i,F in enumerate(reps):
                for j,G in enumerate(C):
                    h=affine(jadd(F,G,p),p)
                    if h is not None and h[1]!=P[1]:
                        ok[i,j]=pow((h[1]-P[1])*den%p,(p-1)//3,p)==1
            mask=ok[np.asarray(ids)[m*V[0]+V[1]],V[2]]
            if not mask.all():
                V=V[:,mask]
                used.append((p,u,int(mask.sum())))
            if V.shape[1]==3:break
        if V.shape[1]==3:break
    assert set(map(tuple,V.T.tolist()))==controls
    print('m',m,'effective (p,u,surviving classes)',used,flush=True)
if __name__=='__main__':
    for m,primes in records.items():certify(m,primes)
    print('CRT modulus',prod(records))
