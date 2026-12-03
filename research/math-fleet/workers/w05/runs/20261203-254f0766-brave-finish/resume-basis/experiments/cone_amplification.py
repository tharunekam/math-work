"""Pointwise local-list probes with a previously known linear cone."""
from math import comb,ceil,log2
from fractions import Fraction

def probe(s,h,a):
    m=s-a; E=sum(sum(comb(s,k) for k in range(h-b)) for b in range(3));best=None
    for d in range(max(2,(h*3)//4),h):
        j0=min(s,(64*d+6)//7)
        # Unrestricted from the first j reaching cap d (the intersection bound).
        end=max(a,j0-1)
        counts=[1]
        for j in range(a+1,end+1):
            cap=min(len(counts),max(2,(7*j)//64))
            counts=[(counts[k] if k<len(counts) else 0)+(counts[k-1] if k else 0) for k in range(cap+1)]
        rem=s-end
        cs=[comb(rem,k) for k in range(rem+1)]
        for r in range(h,min(h+h//3+5,m//2)+1):
            den=r*r-m*(r-d-1)
            if den<=0:continue
            L=m*(d+1)//den
            F=sum(v*cs[r-i] for i,v in enumerate(counts) if 0<=r-i<=rem)
            if not F:continue
            key=Fraction(8*L*E,F)
            if best is None or key<best[0]:best=(key,d,r,L)
    return best
if __name__=='__main__':
    import sys
    for v in sys.argv[1:]:
        s=int(v);h=s//9;a=ceil(2*log2(s))-4;b=probe(s,h,a);print(s,h,a,([round(float(b[0]),6),*b[1:]] if b else None),flush=True)
