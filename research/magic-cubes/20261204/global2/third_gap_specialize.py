"""Exact small third-gap descents and unconditional rank-two full-basis candidates."""
from math import gcd,lcm,prod
from low_index_seeds import points,rows
from third_gap_descent import rational_descent,eisenstein_descent
from sympy import factorint
def data(a,b,k,n,m):
    g=points(a,b,(k,n,m));Dscale=lcm(*(v.denominator for i in (n,m) for v in g[i]))
    # Larger-lower minus smaller-lower is positive on both columns.
    lo,hi=sorted([n,m],key=lambda j:g[j][1])
    a0,b0,c0,e0=[int(z*Dscale) for z in (g[hi][1],g[lo][1],g[hi][0],g[lo][0])]
    d=a0**3-b0**3
    fs={int(p):int(e) for p,e in factorint(d).items()}
    c=prod(p**(e//3) for p,e in fs.items())
    ds=prod(p**(e%3) for p,e in fs.items())
    fs={p:e%3 for p,e in fs.items() if e%3}
    return (a0,b0,c0,e0), Dscale, c, ds, fs,(lo,hi)
def run():
    for k,n,m in [(-8,1,2),(9,1,-3)]:
        for a in range(2,39):
            for b in range(1,a):
                if gcd(a,b)!=1 or not rows(a,b,k,n,m):continue
                rt,S,c,d,fs,ind=data(a,b,k,n,m)
                s,t,rm=rational_descent(fs)
                v,em,vs=eisenstein_descent(fs)
                rankcard=v*t//3
                print(k,a,b,d,rankcard,'local kernels',t,v,'factors',fs,flush=True)
if __name__=='__main__':run()
