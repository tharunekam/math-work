import json
from math import isqrt

def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))

def values(P):
    Y=504*P*P+1
    return (P,Y//13,252*P*P+1,336*P*P+1,1008*P*P+1,12*P-1,12*P+1,1008*P*P+11,452*Y*Y+52)

def replay():
    primes=[q for q in range(2,10000) if prime(q)]
    rows=[]; counts=[]
    for side in [-1,1]:
        ct=[0]*6
        for a in range(1,575):
            for b in range(2301//(2*(a+1))-1):
                for c in range(2301//((a+1)*(b+2))-1):
                    assert (a+1)*(b+2)*(c+2)<=2301
                    ct[0]+=1
                    if side==-1 and not (a%2==1 and b%2==1 and c%2==0): continue
                    if side==1 and not (a%2==1 and b%2==0 and c%2==1): continue
                    ct[1]+=1
                    M=5**a*7**b*113**c
                    P=(M-side)//12
                    assert 12*P+side==M and P%2==1
                    if P<=113: continue
                    ct[2]+=1
                    v=values(P); N=v[-1]
                    if N%360360 or N%17 not in (13,15): continue
                    assert (504*P*P+1)%13==0
                    ct[3]+=1
                    hit=next(((i,q) for i,z in enumerate(v[:3]) for q in primes if z>q and z%q==0),None)
                    if hit:
                        rows.append([side,a,b,c,0,*hit]); continue
                    ct[4]+=1
                    hit=next(((j,d,t) for j,d,t in [(1,47,2),(1,499,2),(1,541,2),(1,6133,2),(3,69,4)] if (N-j)%d==0 and d*d<N-j and 2*t>j+2),None)
                    assert hit is not None,(side,a,b,c)
                    assert sum((hit[1]%k==0)+(k*k!=hit[1] and hit[1]%k==0) for k in range(1,isqrt(hit[1])+1))==hit[2]
                    rows.append([side,a,b,c,1,*hit]); ct[5]+=1
        counts.append(ct)
    # Full smooth core exponents include fixed 7*113.
    bands=[0,0,0,0]; configs=0
    for a in range(1,575):
        for b in range(1,1150//(2*(a+1))):
            for c in range(1,1150//((a+1)*(b+1))):
                T=(a+1)*(b+1)*(c+1)
                assert T<=1150
                bands[0 if T<=460 else 1 if T<=575 else 2 if T<=767 else 3]+=1
                configs+=4*(1 if b==1 else 2)*(1 if c==1 else 3)
    # Base residue choices for arbitrary simple-root lifts. Index into values:
    # 0=P,1=p,2=R,3=A165,4=B165,5=A9205,6=B9205,7=C9205,8=N.
    # For a=1 at 5 a lift must avoid both 25|A165 and 25|A9205/B9205.
    roots5=[]
    for side,x in [(5,3),(6,2)]:
        opts=[z for z in range(x,25,5) if values(z)[3]%25 and values(z)[side]%25]
        assert opts
        # At the linear root mod25, A165 is still exactly 5-divisible.
        z=next(z for z in range(x,25,5) if values(z)[side]%25==0)
        assert values(z)[3]%25!=0
        roots5.append([side,x,opts[0],z])
    # At 7,113 all indicated roots are simple and other polynomials are units.
    # We use the numerator Y instead of p when l!=13.
    roots=[]
    for l,choices in [(7,[(0,1),(5,3),(6,4)]),(113,[(0,1),(5,66),(6,47),(7,8)])]:
        for side,x in choices:
            v=values(x)
            assert x%l and (504*x*x+1)%l and v[2]%l and v[3]%l and v[4]%l
            assert all((v[i]%l==0)==(i==side) for i in [5,6,7])
            if side: assert (12 if side in [5,6] else 2016*x)%l
            roots.append([l,side,x])
    # Fixed primes: ensure exact assigned valuations for all eight forms.
    fixed=[]
    for l,x,e in [(2,1,6),(3,1,2),(11,14,2),(13,3,2),(17,1,1),(17,4,1)]:
        v=values(x); assert x%l and v[2]%l
        if l==13: assert (504*x*x+1)%13==0 and (504*x*x+1)%169!=0
        else: assert (504*x*x+1)%l
        assert all(v[i]%l for i in (5,6,7))
        assert all((v[i]%l==0)==(l==11 and i==3) for i in (3,4))
        if l==11: assert v[3]%121
        if l in (2,3,11,13): assert v[-1]%(8 if l==2 else 9 if l==3 else l)==0
        if l==17: assert v[-1]%17 in (13,15)
        fixed.append([l,x,e])
    # Independent finite checks of the parity/square/cube obstructions.
    assert [((5**a*7**b*113**c)%24,a,b,c) for a in range(2) for b in range(2) for c in range(2) if (5**a*7**b*113**c)%24 in (11,13)]==[(13,1,0,1),(11,1,1,0)]
    assert all((1008*x*x+11)%5 for x in range(5))
    assert all((1008*x*x+11)%7==4 for x in range(7))
    assert all(x*x%8!=3 for x in range(8))
    assert all(x**3%7!=4 for x in range(7))
    return {'counts':counts,'certificates':rows,'bands':bands,'core_profiles':sum(bands),'side_and_branch_profiles':configs,'roots5':roots5,'roots':roots,'fixed':fixed}

if __name__=='__main__': print(json.dumps(replay(),separators=(',',':')))
