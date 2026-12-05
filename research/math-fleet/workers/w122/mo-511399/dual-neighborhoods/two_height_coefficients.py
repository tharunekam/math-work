"""Enumerate all two-height coefficient square products at a specified height."""
from itertools import combinations
from math import isqrt
from pell_fibers import records,factors
import gzip,json,sys
H=[1,3,2,8,4,7,5,24,15,6,120,13,11,10,9,21,20,17,35,41,29,14,73,39,48,33,34,12,161,40,168]
if __name__=='__main__':
    L=10**int(sys.argv[1])
    for u,v in combinations(sorted(H),2):
        k=v-u;fs=factors(k);cs={}
        for U,V in records(u*v,k,fs,2*u*v*L+u+v):
            a,r=divmod(U-u-v,2*u*v)
            if r or not 1<=a<=L:continue
            A=1+u*a;B=1+v*a;assert isqrt(A*B)**2==A*B
            d=1;n=A
            for p in fs:
                i=0
                while n%p==0:n//=p;i+=1
                if i%2:d*=p
            assert isqrt(A//d)**2*d==A and isqrt(B//d)**2*d==B
            cs[a]=d
        print(json.dumps([[u,v],[[str(a),d]for a,d in sorted(cs.items())]],separators=(',',':')),flush=True)
