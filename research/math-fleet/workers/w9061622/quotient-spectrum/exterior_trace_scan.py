"""Integer scan of the trace transfers from the three square eigenspaces."""
from math import isqrt

def minr(q,p):
    H=q*q+q+1
    rr=[]
    for i,(d,g,e,t) in enumerate([(p-1,q,H-p,p-q-1),(p,q+4,3*p,p),(2*p,q+2,2*p,0)]):
        square=isqrt(g)**2==g
        for r in range(d+1):
            if r*g<e:continue
            if not square and ((d-r)%2 or r*(r*g-e)<t*t):continue
            rr.append(r);break
        else: return None
    return rr

def check(q,dim=True):
    H=q*q+q+1
    least=None
    for p in range((H+3)//4,q*(q+1)//2+2):
        L=4*p-H
        if L<=0:continue
        rr=minr(q,p)
        if not rr:continue
        r0,r1,r2=rr
        trace=q*r0+(q+4)*r1+(q+2)*r2-H-4*p
        for s in range(2*q+2,6*q+10):
            if L*s<16*p or (dim and 1+sum(rr)>s):continue
            wedges=s*(s-1)-8*p
            if wedges<0:continue
            upper=(s+isqrt(s*s+4*s*wedges))//2
            if upper<(q+1)*(s-2*q-2):continue
            principal=4*p*s-16*p*(q+1)+(q+1)**2*L
            gap=(trace-upper)*L+principal
            row=(gap,p,s,trace,upper,*rr)
            if least is None or row<least:least=row
    return least
if __name__=='__main__':
    for q in [12,14,16,18]:
      print(q,check(q),check(q,False))
