import json
import math
import sys
from pathlib import Path

def check(classes,evidence,limit):
    row=next(row for row in classes if row["d"]==1519)
    step=int(row["period"])
    E=2*int(row["A"])-1
    valid=0
    bins={}
    passing=[]
    ords=[int(s) for s in evidence["possibleOrders"]]
    for x in map(int,row["residues"]):
        for b in range(4):
            base=x+b*step
            if base%24 not in (1,5,19,23):continue
            valid+=1
            for k in range(base,limit+1,4*step):
                # The largest possible order divides both E and k^4.
                g=math.gcd(pow(k,4,E),E)
                bins[g]=bins.get(g,0)+1
                if g not in ords:raise ArithmeticError(g)
                N=(k*k)**2+1
                if pow(3,g,N)==1:passing.append(str(k))
    if valid!=1024:raise ArithmeticError(valid)
    return dict(tested=sum(bins.values()),histogramGCD={str(d):n for d,n in sorted(bins.items())},passingParameters=sorted(passing,key=int))

if __name__=="__main__":
    here=Path(__file__).resolve().parent
    ref=json.loads((here/"proper-orders-220.json").read_text())
    old=json.loads((here/"../quartic-classes/quartic-classes.json").read_text())
    recent=json.loads((here/"proper-parameter-range.json").read_text())
    actual=check(old,ref,int(recent["maximumParameter"]))
    for k,v in actual.items():
        assert v==recent[k]
    print(json.dumps({"crossChecked":actual["tested"],"agreeingGcdBins":len(actual["histogramGCD"]),"passingParameters":actual["passingParameters"],"originalRootVerdict":None},indent=2))
