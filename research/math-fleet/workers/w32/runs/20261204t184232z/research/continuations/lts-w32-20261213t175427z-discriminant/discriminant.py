from collections import defaultdict
from itertools import product
from math import gcd,isqrt
import json

def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def conj(z): return (z[0],-z[1])
def norm(z): return z[0]**2+z[1]**2

def trial(q,a,b):
    P=a*a+b*b; B=q-1; Umax=2*B*B
    assert q%2==0 and gcd(a,b)==1 and (a+b)%2 and P>Umax
    A=(a,b); beta=conj(A); A2=mul(A,A)
    S=list(product(range(-B,B+1),repeat=2)); buckets=defaultdict(list)
    for z in S: buckets[norm(z)].append(z)
    labels=defaultdict(set); words=0
    for d1,d2 in product(S,repeat=2):
        E=norm(d1)+norm(d2)
        if E%2==0: continue
        H=mul(d1,conj(d2)); L=P*E+2*mul(A2,H)[0]
        assert L>0
        labels[L].add((*H,E)); words+=1
    r=isqrt(16*B**4//P)
    shifts=[t for t in product(range(-r,r+1),repeat=2) if P*norm(t)<=16*B**4]
    env=square=normfit=actual=0; false_square=None; false_normfit=None
    for L,real in sorted(labels.items()):
        X,Y,E0=min(real); recovered=set()
        for t in shifts:
            x,y=mul(beta,t); H=(X+x,Y+y); E=E0-2*mul(A,t)[0]
            M=norm(H)
            if M>Umax**2 or not 0<E<=2*Umax or E%2==0: continue
            env+=1
            D=E*E-4*M
            if D<0: continue
            d=isqrt(D)
            if d*d!=D or (E+d)%2: continue
            U,V=(E+d)//2,(E-d)//2
            if not 0<=V<=U<=Umax: continue
            square+=1; key=(*H,E)
            if key not in real and false_square is None: false_square=[L,*key,U,V]
            if U not in buckets or V not in buckets: continue
            normfit+=1
            assert U>0
            for z in buckets[U]:
                x,y=mul(H,conj(z))
                if x%U or y%U: continue
                w=(x//U,-y//U)
                if max(map(abs,w))<=B and norm(w)==V:
                    recovered.add(key); break
            else:
                if false_normfit is None: false_normfit=[L,*key,U,V]
        assert recovered==real, (q,a,b,L,recovered^real)
        actual+=len(real)
    return dict(q=q,a=a,b=b,P=P,n=q**4//2,words=words,K=len(labels),congruence_envelope=env,discriminant_fit=square,individual_norm_fit=normfit,actual_HE=actual,first_square_false_positive=false_square,first_normfit_false_positive=false_normfit)

if __name__=='__main__':
    cases=[(4,3,4),(4,4,7),(4,8,9),(6,5,6),(6,7,12),(6,16,19),(8,7,8),(8,11,20),(8,33,40),(10,9,10),(10,17,30),(10,55,66)]
    # Last pair must be coprime; use 55,68.
    cases[-1]=(10,55,68)
    print(json.dumps([trial(*c) for c in cases],separators=(',',':')))
