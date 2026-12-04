import hashlib
import json
from pathlib import Path
import random
import subprocess
import numpy as np

HERE=Path(__file__).resolve().parent
BIN=HERE/'fixed_shift-bin'
IMG=((1,2),(2,3),(1,4),(3,2))
def word(k):
    q=1
    for b in bin(k)[2:]:q=IMG[q-1][int(b)]
    return q

def is_singular(v,p,n):
    # Independent dense Gaussian elimination, with row swaps and NumPy int64 intermediates.
    a=np.array(v[:2*n-1],dtype=np.int64)[np.add.outer(np.arange(n),np.arange(n))]%p
    for j in range(n):
        piv=np.flatnonzero(a[j:,j])
        if not len(piv):return True
        h=j+int(piv[0])
        if h!=j: a[[h,j]]=a[[j,h]]
        if j+1<n:
            coeff=a[j+1:,j]*pow(int(a[j,j]),-1,p)%p
            a[j+1:,j:]=(a[j+1:,j:]-np.multiply.outer(coeff,a[j,j:]))%p
    return False

def main():
    rng=random.Random(491143)
    cases=[]
    for p in (2,3,5,7,998244353):
        for k in (0,17,1379):
            n=128;v=[word(k+i) for i in range(2*n)]
            cases.append((n,k,p,v,False))
    for p in (2,5,998244353):
        for shape in ('random','geometric','prefix-zero','zero','single-impulse'):
            n=33
            if shape=='random':v=[rng.randrange(p) for _ in range(2*n)]
            elif shape=='geometric':v=[pow(2,i,p) for i in range(2*n)]
            elif shape=='prefix-zero':v=[0]*12+[rng.randrange(p) for _ in range(2*n-12)]
            elif shape=='zero':v=[0]*2*n
            else:v=[int(i==n-1) for i in range(2*n)]
            cases.append((n,0,p,v,True))
    tested=zeros=0;counts=[]
    for n,k,p,v,custom in cases:
        args=[str(BIN),str(n),str(k),str(p)]
        if custom:args.append(','.join(map(str,v)))
        expected=[m for m in range(1,n+1) if is_singular(v,p,m)]
        result=json.loads(subprocess.check_output(args,text=True));assert result['modular_zero_orders']==expected,(n,k,p,custom,expected,result)
        tested+=n;zeros+=len(expected);counts.append(len(expected))
    print(json.dumps({'cases':len(cases),'dense_finite_field_determinants':tested,'singular_cases_by_order':zeros,'singular_counts_by_stream':counts,'maximum_direct_order':128,'seed':491143,'source_sha256':hashlib.sha256((HERE/'fixed_shift.cpp').read_bytes()).hexdigest()}))
if __name__=='__main__':main()
