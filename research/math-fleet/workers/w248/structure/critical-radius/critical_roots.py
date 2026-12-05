"""Locate critical-circle roots and certify each disk by exact integer arithmetic.

Input is a JSON list of pairs [modulus, signed distance histogram].  Output
retains the rational centers and the integer-Rouche gate for reproducibility.
"""
import cmath
import csv
from math import pi, sqrt, floor
import sys
import json

Q=(sqrt(5)-1)/2
CENTER_UNIT=10**15
RADIUS_DEN=10**12

def eval_horner(h,z):
    p=0j
    dp=0j
    for a in reversed(h):
        dp=dp*z+p
        p=p*z+a
    return p,dp

def refine(h,z):
    for _ in range(32):
        f,d=eval_horner(h,z)
        if d==0: raise ArithmeticError('zero numerical derivative')
        shift=f/d
        z-=shift
        if abs(shift)<1e-16: break
    return z

def integer_value(h,x,y):
    # Return C^D P((x+i y)/C) as a pair of exact integers.
    ar,ai=0,0
    scale=1
    for v in reversed(h):
        ar,ai=ar*x-ai*y+v*scale,ar*y+ai*x
        scale*=CENTER_UNIT
    return ar,ai

def certify(h,x,y):
    C=CENTER_UNIT
    R=RADIUS_DEN
    d=len(h)-1
    assert x*x+y*y<=C*C and d*2<=R
    ar,ai=integer_value(h,x,y)
    dr,di=integer_value([j*h[j] for j in range(1,d+1)],x,y)
    # Absolute value is bounded above by the one-norm, below by max-norm.
    # For |z|≤1, |w|=1/R, the total Taylor remainder of order >=2
    # is at most sum(h)*d^2/R^2, since d/R<=1/2.
    margin=max(abs(dr),abs(di))*C*R-(abs(ar)+abs(ai))*R**2-sum(h)*d*d*C**d
    if margin<=0: raise ArithmeticError('integer Rouche test failed')
    return margin

def run(n,h):
    d=len(h)-1
    assert h[:5]==[1,4,11,20,32] and h[-1]>0
    padded=h+[0,0]
    loss=[(k,padded[k-1]+padded[k-2]-padded[k]) for k in range(5,len(padded))]
    assert all(c>=0 for k,c in loss)
    prob=[(k,c*Q**k) for k,c in loss if c]
    total=sum(w for k,w in prob)
    T=sum(k*w for k,w in prob)/total
    var=sum(((k/T)-1)**2*w for k,w in prob)/total
    m=floor(T)
    v=[x*Q**i for i,x in enumerate(h)]
    norm=sum(v)
    tv=sum(abs((v[i]/norm if i<len(v) else 0)-(1/m if i<m else 0)) for i in range(max(m,len(v))))/2
    import numpy as np
    candidates=[complex(z) for z in np.roots(list(reversed(h))) if z.imag>1e-8 and abs(z)<1]
    out=[]
    for k in (1,2):
        pick=min(range(len(candidates)),key=lambda j:abs(T*cmath.log(candidates[j]/Q)-2j*pi*k))
        z=refine(h,candidates.pop(pick))
        x,y=round(z.real*CENTER_UNIT),round(z.imag*CENTER_UNIT)
        margin=certify(h,x,y)
        assert y>CENTER_UNIT//RADIUS_DEN
        off=T*cmath.log(complex(x,y)/(CENTER_UNIT*Q))-2j*pi*k
        out.append((x,y,abs(off),margin.bit_length()))
    assert (out[0][0]-out[1][0])**2+(out[0][1]-out[1][1])**2> (2*CENTER_UNIT//RADIUS_DEN)**2
    return [n,d,T,var,tv,*out[0],*out[1]]

def main():
    data=json.load(open(sys.argv[1]))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['n','diameter','mean_defect','relative_variance','tilted_uniform_TV','real1_E15','imag1_E15','scaled_offset1','integer_margin_bits1','real2_E15','imag2_E15','scaled_offset2','integer_margin_bits2'])
    for n,h in data: out.writerow(run(n,h))

if __name__=='__main__': main()
