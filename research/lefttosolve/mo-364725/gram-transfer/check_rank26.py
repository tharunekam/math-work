#!/usr/bin/env python3
"""Exact arithmetic for physical support-count lemmas and exact common-basis cuts.
The geometry, small-minor bounds and Gram-transfer lemma are mathematical inputs.
"""
# If all support degrees >=4, 4k+d+1<=2n and k>=3d.
# For n<=30 every support degree must be 4; then e>=40-n and e<=n-22.
assert all(13*d+1>60 for d in range(5,31))
assert all(40-n>n-22 for n in range(1,31))
# No singleton, no sparse pair on either side: d>=5 implies k>=13.
assert all(8*k-k//2+1>4*23 for k in range(13,23))
# With every degree <=4, choose d=4. Here ell is the neighbor-column
# degree deficit, h is the double-row count, e is the unseen-row count,
# and f is a lower bound on the far columns meeting double rows.
for n in range(4,24):
    for k in (10,11,12):
        j=0 if k==10 else 3
        for ell in range(5):
            for e in range(n-3):
                h=3*k-ell-n+4+e
                if not 0<=h<=n-4-e: continue
                f=max(0,h-j)
                if f>n-1-k: continue
                if 2*f-(7-ell)>4*e: continue
                raise AssertionError((n,k,ell,e,h,f))
print('PASS: sparse support counts (single through 30; pair through 23)')

def ranks(p,N=30):
    B=[0]
    for n in range(1,N+1):
        H=1 if n<=4 else 2 if n<=7 else 4 if n<=10 else 16 if n<=12 else None
        v=max(0,n-sum(p**i<=H for i in range(1,10))) if H is not None else 0
        if 3<=n<=30: v=max(v,1+B[n-3])
        if 5<=n<=23: v=max(v,min(1+B[n-1],2+B[n-5]))
        B.append(max(v,B[-1]))
    return B
B2,B3=ranks(2),ranks(3)
print('Binary rank lower bounds:',B2)
print('Ternary rank lower bounds:',B3)

def cuts(r):
    out=[]
    for u in range(r+1):
        for v in range(r+1):
            w=u+v-r
            if w<2: continue
            for a in range(w.bit_length(),w+1):
                for z in range(2,w+1):
                    if a+z>=w: continue
                    if 4**w*2**(2*(w-a))*3**(2*(w-z))>(w+1)**(w+1): continue
                    bmin=max(8,a,B2[u])
                    cmin=max(10,z,B3[v])
                    for b in range(bmin,u-z):
                        for c in range(cmin,min(v-a-1,r-b-1)+1):
                            if u-b<=w-a and v-c<=w-z:
                                out.append((u,v,w,a,z,b,c))
    return out
for r in range(27):
    assert not cuts(r),(r,cuts(r))
assert cuts(27)==[(27,19,19,6,12,14,12)]
print('PASS: no necessary failed cuts at ranks 0--26')
print('Sole necessary rank-27 tuple:',cuts(27))
