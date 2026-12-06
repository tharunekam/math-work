"""Visit every subset and test its exact lcm and integer product directly."""
from itertools import combinations
from math import gcd,lcm,isqrt,prod
def direct(rows):
    runs=0
    passes=[]
    def visit(i,M,L):
        nonlocal runs
        if i==len(rows):
            runs+=1
            if M!=1 and (2*M-1)%L==0:passes.append(str(2*M))
            return
        order,prime=rows[i]
        visit(i+1,M,L)
        visit(i+1,M*prime,lcm(L,order))
    visit(0,1,1)
    return {"subsets":runs,"passingModuli":sorted(passes,key=int),"fourthPowerWitnesses":[str(isqrt(isqrt(int(n)-1))) for n in passes if isqrt(isqrt(int(n)-1))**4==int(n)-1]}

if __name__=="__main__":
    import json
    from pathlib import Path
    from classify import eligible
    rows=eligible(160,Path(__file__).resolve().parent)
    result=direct(rows)
    print(json.dumps(result,indent=2))
