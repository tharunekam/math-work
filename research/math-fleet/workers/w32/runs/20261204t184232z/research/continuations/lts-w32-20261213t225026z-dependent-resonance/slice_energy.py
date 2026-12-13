from itertools import product
import numpy as np
import json

def group(q,L):
    shifts=[(a,b,c) for a,b,c in product(range(q),repeat=3) if 0<=c-a+b<q]
    A=np.ones((1,1,1),dtype=object)
    S=[1];out=[]
    for ell in range(1,L+1):
        s=A.shape[0];m=s+q-1
        B=np.zeros((m,m,m),dtype=object)
        for a,b,c in shifts:B[a:a+s,b:b+s,c:c+s]+=A
        A=B
        T=[0]*(len(S)+q-1)
        for k,v in enumerate(S):
            for a in range(q):T[k+a]+=v
        S=T
        h=ell*(q-1)//2
        v=int(S[h]);e=int(A[h,h,h]);U=v*v;E=e*e
        out.append(dict(q=q,ell=ell,S=str(v),e=str(e),U=str(U),E=str(E),ambient=str(q**(2*ell)),growth_numerator=str(U**3),growth_denominator=str(2**ell*E),growth_positive=U**3>2**ell*E))
    return out
if __name__=='__main__':
    print(json.dumps(group(4,14)+group(5,11),separators=(',',':')))
