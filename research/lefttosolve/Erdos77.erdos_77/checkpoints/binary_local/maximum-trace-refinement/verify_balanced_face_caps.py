from itertools import combinations
from math import comb
import json

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def tail(A,h,r,bound):
    lo=max(bound+1,r-(A-h),0)
    hi=min(h,r)
    if lo>hi: return 0
    term=C(h,lo)*C(A-h,r-lo)
    result=term
    for i in range(lo,hi):
        term=term*(h-i)*(r-i)//((i+1)*(A-h-r+i+1))
        result+=term
    return result

def budget(t,D,slack):
    m=2*t
    A=C(m-1,t)
    cycles,r=divmod(D,A)
    total=C(A,r)
    fails=0
    for j in range(t,m-1):
        h=C(j,t)
        upper=(D*h+A-1)//A+slack
        fails+=C(m,j)*tail(A,h,r,upper-cycles*h)
    return fails,total

def threshold(t,D):
    good,allsets=budget(t,D,0)
    if good < allsets:
        return 0
    lo,hi=0,min(D,C(2*t-1,t))
    while hi-lo>1:
        mid=(hi+lo)//2
        n,d=budget(t,D,mid)
        if n<d: hi=mid
        else: lo=mid
    return hi

def brute(t,D,z):
    m=2*t
    I=(1<<m)-1
    P=sorted(sum(1<<i for i in p) for p in combinations(range(m),t) if 0 in p)
    a,r=divmod(D,len(P))
    F=[v for v in range(I) if t<=v.bit_count()<m-1]
    bad=0
    good=0
    first=None
    samples=0
    for S in combinations(P,r):
        capbad=False
        samples+=1
        for f in F:
            h=C(f.bit_count(),t)
            val=a*h + sum((p & ~f)==0 or ((p^I)&~f)==0 for p in S)
            if val>(D*h+len(P)-1)//len(P)+z:
                bad+=1
                capbad=True
        if not capbad:
            good+=1
            if first is None: first=list(S)
    assert (bad,samples)==budget(t,D,z)
    assert good>0
    return dict(distinct_residues=samples,admissible=good,first_admissible=first)

def run():
    items=[]
    for t,D in [(2,12),(3,20),(3,73),(3,75),(4,64),(4,127),(4,70),
                (5,256),(6,512),(7,1024),(8,8192),(9,32768)]:
        z=threshold(t,D)
        n,d=budget(t,D,z)
        assert n<d and (not z or budget(t,D,z-1)[0]>=d)
        A=C(2*t-1,t)
        q,r=divmod(D,A)
        item=dict(t=t,D=D,partitions=A,cycles=q,residue=r,upper_slack=z,
                  numerator_bits=n.bit_length(),denominator_bits=d.bit_length())
        if t<=3: item.update(brute(t,D,z))
        items.append(item)
    return items

if __name__=="__main__":
    print(json.dumps(run(),indent=2))
