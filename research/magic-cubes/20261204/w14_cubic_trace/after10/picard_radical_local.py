"""Test necessary local conditions on the homogeneous last-corner cube forms."""
from ast import literal_eval
from pathlib import Path
from collections import Counter
import numpy as np

def forms():
    out=[]
    for line in Path('picard_radicals.dat').read_text().splitlines():
        a,b=line.split('] [');key=tuple(literal_eval(a+']'));co=literal_eval('['+b)
        while (len(co)-1)%3:co.insert(0,0)
        out.append((key,co))
    return out

def masks(co,p,q):
    def eval_poly(coeffs,x):
        y=np.zeros(len(x),dtype=np.int64)
        for z in coeffs:y=(y*x+(z%q))%q
        return y
    h=np.zeros(q,dtype=bool);h[[pow(x,3,q) for x in range(q)]]=True
    finite=h[eval_poly(co,np.arange(q))];inf=h[eval_poly(co[::-1],np.arange(0,q,p))]
    return finite,inf

if __name__=='__main__':
    hs=forms();sur=[];counts=Counter()
    powers=[(2,32),(3,81),(7,49),(13,169),(19,361),(31,31),(37,37),(43,43),(61,61),(67,67),(73,73),(79,79),(97,97),(103,103),(109,109),(127,127),(139,139),(151,151),(157,157),(163,163),(181,181),(193,193),(199,199)]
    for key,co in hs:
        for p,q in powers:
            a,b=masks(co,p,q)
            if not a.any() and not b.any():
                counts[q]+=1;break
        else:sur.append(key)
    print("forms",len(hs),"locally obstructed",len(hs)-len(sur),"first obstruction",dict(counts),"survive",len(sur))
