import json
import math
from itertools import accumulate
from pathlib import Path

UNIT=10**6

def prove(n,ref,old,stored):
    budget=old["energyThreshold"]-2
    assert stored["energyUpperUsed"]==budget
    profiles=[]
    for i in range(n):
        distances=[abs(i-j) for j in range(n)]
        counts=[distances.count(d) for d in range(1,n)]
        h=counts.count(2)
        # Fill the most frequent distance with the smallest label first.
        reduced=sorted([d for d,c in zip(range(1,n),sorted(counts,reverse=True)) for _ in range(c)])
        lows=[0]+reduced
        comps=reduced+[n]
        direct=sum(distances)
        cmean=max(sum(comps),n*n-(direct+math.isqrt(2*h*budget)))
        profiles.append((list(accumulate(lows,initial=0)),list(accumulate(comps,initial=0)),lows+[0],comps+[0],sum(lows),cmean))
    center=sorted(range(n),key=lambda j:(abs(2*j-(n-1)),j))
    best=2*UNIT
    worst=None
    for cell in range(200,800):
        theta,t,U=0,0,UNIT
        while_count=0
        while theta<UNIT and while_count<24:
            while_count+=1
            cap=(cell+1)*5000-theta
            m,r=divmod(n*(UNIT-theta),cap)
            low,inv,com=None,0,None
            for pl,pc,al,ac,mean,cm in profiles:
                x=theta*mean+cap*pl[m]+r*al[m]
                y=theta*cm+cap*pc[m]+r*ac[m]
                low=x if low is None else min(low,x)
                com=y if com is None else min(com,y)
                L=x//(n*n)
                inv-=(-UNIT*UNIT)//L
            v=[theta]*n
            for j in center[:m]:v[j]+=cap
            if r:v[center[m]]+=r
            accum=0
            quad=0
            for x in v[:-1]:
                accum+=x
                quad+=2*accum*(n*UNIT-accum)
            t=max(t,cell*5000*low//(UNIT*n*n),quad//(UNIT*n**3),n*UNIT**2//inv)
            U=min(U,UNIT-com//(n*n))
            new=t*UNIT//U
            if new<=theta:break
            theta=new
        if theta<UNIT:
            scaled=t*UNIT**2//(U*U)
            if scaled<best:
                best=scaled
                worst=dict(cell=cell,t=str(t),U=str(U))
    assert best==stored["squaredScaleMillionths"] and worst==stored["worstCell"]
    def good(energy):
        p=(256*best-UNIT)*energy
        q=256*UNIT*n**2
        return int(ref["units"])*sum(math.factorial(8)//math.factorial(i)*p**i*q**(8-i) for i in range(9))>int(ref["normalizedUpper"])*math.factorial(8)*q**8
    e=stored["energyThreshold"]
    assert good(e) and not good(e-2) and e<=budget+2
    return e

if __name__=="__main__":
    root=Path(__file__).resolve().parent
    load=lambda name:json.loads((root/name).read_text())
    old={r["n"]:r for r in load("energy-row-scales.json")["rows"]}
    ref={r["order"]:r for r in load("../../arithmetic/natural-normalized-21-169.json")["rows"]}
    rows=load("position-row-scales.json")["rows"]
    for row in rows:
        n=row["n"]
        prove(n,ref[n],old[n],row)
    print(json.dumps({"verifiedOrders":[r["n"] for r in rows],"cells":600*len(rows),"method":"individual path positions, explicit sorted multiplicities, direct optimal box filling, cut sums and reciprocal rounding","originalRootVerdict":None},indent=2))
