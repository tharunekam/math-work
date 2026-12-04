"""Finite places of the degree-30 primitive positive trace-three equation."""
from pathlib import Path
from ast import literal_eval
import numpy as np
terms={}
for line in Path(__file__).with_name('reduced_polynomial.txt').read_text().splitlines():
    if not line.startswith('TERM '):continue
    _,i,j,vec=line.split(' ',3)
    terms[int(i),int(j)]=literal_eval(vec)

def mask(p):
    r,s=np.indices((p,p),dtype=np.int64);s3=(r**3+s**3)%p;w=(r*s)%p
    feats=(np.ones_like(w),s3,w,w*w%p,w*w%p*w%p)
    coeff=[terms[x] for x in [(0,0),(3,0),(1,1),(2,2),(3,3)]]
    assert terms[3,0]==terms[0,3]
    ok=np.zeros_like(w,dtype=bool)
    for b in range(p):
        vals=[]
        for row in coeff:
            z=0
            for c in row:z=(z*b+c)%p
            vals.append(z)
        poly=sum(z*x for z,x in zip(vals,feats))%p
        ok|=poly==0
    return ok

if __name__=='__main__':
    import unequal_trace as ex
    ex.mask=mask
    ex.main()
