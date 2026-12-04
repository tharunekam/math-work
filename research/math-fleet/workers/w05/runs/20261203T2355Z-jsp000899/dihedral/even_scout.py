from collections import Counter,defaultdict
from itertools import combinations
import math
import numpy as np

def test(m):
    h=m//2
    q=math.pi/m
    z=np.exp(1j*q*(2*np.arange(m)+1))
    c=np.cos(q*(2*np.arange(h)+1)); a=2-2*np.cos(2*q*np.arange(1,h+1))
    A={round(x,7) for x in a}
    slopes=[(i,j) for i,j in combinations(range(m),2)]
    radii={}
    for i,b in enumerate(a):
        for j,t in enumerate(c):
            d=t*t-1+b
            if d< -1e-7: continue
            for s in (-1,1):
                r=t+s*math.sqrt(max(0,d))
                if r<0.00001:continue
                if any(abs(((z[i]-r).conjugate()*(z[j]-r)).imag)<1e-7 for i,j in slopes): continue
                C={round(y,7) for y in 1+r*r-2*r*c}
                radii[round(r,6)]=C-A
    rows=list(radii.items()); pairs=[]
    for (r,C),(t,T) in combinations(rows,2):
        if len(A|C|T)<m:pairs.append((r,t,len(A|C|T)))
    print(m, len(rows),Counter(len(C) for r,C in rows),len(pairs),pairs[:12],[(r,len(C)) for r,C in rows if len(C)<h-1],flush=True)
if __name__=='__main__':
    for m in range(8,34,2):test(m)
