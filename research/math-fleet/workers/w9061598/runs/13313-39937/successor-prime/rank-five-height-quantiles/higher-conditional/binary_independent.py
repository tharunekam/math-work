"""Independent floor-root computation for the three binary-source tip products."""
import bisect
import itertools
import math
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
MARKS = [13313,39937,1238926361552897,93461639715357977769163558199606896584051237541638188580280321]
C = (2**3328+1)//((2**256+1)*MARKS[0]*MARKS[1])
TIPS = [1048573,2147483647,68718952447,457431196663807,1195321543491583,3495987170885959291,54795854917455054847]


def powers(base, limit):
    value = 1
    while value <= limit:
        yield value
        value *= base


def positive_root(x, n):
    if n == 1:
        return x
    # An estimate only seeds the integer correction; both endpoints are checked.
    shift = max(0, x.bit_length()-48)
    estimate = math.exp((math.log(x >> shift) + shift*math.log(2))/n)
    y = max(1, int(estimate))
    step = max(2, y >> 42)
    lo, hi = max(0,y-step), y+step
    while lo**n > x:
        step *= 2
        lo = max(0,y-step)
    while hi**n <= x:
        step *= 2
        hi = y+step
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**n <= x:
            lo = mid
        else:
            hi = mid
    assert lo**n <= x < (lo+1)**n
    return lo


def verify(tips, expected):
    rmin,rmax=2**67,2**68-1
    limit=C*(2**75)//(2**75-1)
    cap=limit//(2*rmin)
    small=sorted(a*b for a in powers(MARKS[0],cap) for b in powers(MARKS[1],cap//a))
    actual={}
    for size in range(len(tips)+1):
        for subset in itertools.combinations(tips,size):
            ell=math.prod(subset)
            if ell%512 != 1:
                continue
            for F in powers(MARKS[2],cap//ell):
                if ell*F%6656 != 1:
                    continue
                for j,P in enumerate(powers(MARKS[3],cap//(ell*F))):
                    a=2*ell*F*P
                    row=actual.setdefault(j,[0,0,0])
                    t,l,h=1,rmin,rmax
                    while a*l <= limit:
                        ia=bisect.bisect_right(small,C//(a*h))
                        ib=bisect.bisect_right(small,limit//(a*l))
                        for m in small[ia:ib]:
                            coef=a*m
                            if (coef*pow(13313,t,39936)-C-13313)%39936:
                                continue
                            row[0]+=1
                            root=positive_root(C//coef,t)
                            first=max(root+1,rmin)
                            r=first+(13313-first)%39936
                            while r<=rmax and coef*r**t<=limit:
                                if coef*r**t>C:
                                    row[1]+=1
                                    if C%r==0:
                                        row[2]+=1
                                r+=39936
                        t,l,h=t+1,l*rmin,h*rmax
    target={z["j"]:[z["roots"],z["inProgression"],z["actualDivisors"]] for z in expected}
    assert actual==target, (actual,target)
    print("INDEPENDENT_BINARY_ROOTS",len(tips),sum(z[0] for z in actual.values()),
          sum(z[1] for z in actual.values()),sum(z[2] for z in actual.values()),flush=True)


def main():
    read=lambda file:json.loads((HERE/file).read_text(encoding="utf-8"))
    base=[]
    for tag in ("00","02","05","09"):
        base.extend(read("binary-r67-p"+tag+".json")["shards"])
    verify(TIPS,base)
    for q in (633384854939009810431,876840714899629801471):
        verify([*TIPS,q],read("binary-r67-extra-"+str(q)+".json")["shards"])
    residues={math.prod(s)%512 for k in range(len(TIPS)+1) for s in itertools.combinations(TIPS,k)}
    for m in (4,16,64,256):
        assert all((m-1)*s%512!=1 for s in residues)


if __name__=="__main__":
    main()
