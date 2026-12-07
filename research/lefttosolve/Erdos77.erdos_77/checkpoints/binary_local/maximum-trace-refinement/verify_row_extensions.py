"""Test the row-extension transformations against an exact Pascal donor."""
from math import comb
import json

def verify(B=56,M=3):
    U=lambda a,b:comb(a+b,a)
    P=lambda a,b:1+a*b
    E=lambda a,b:U(a,b)-P(a,b)
    den=64*16**(B-2)
    weights=[den,den,den//64]
    stop,high=4,True
    for i in range(3,B+1):
        if i>stop:
            stop,high=stop*stop,not high
        weights.append(weights[-1]*(9 if high else 1)//16)
    thresholds=[1,4,16,256]
    def delay(s):
        return thresholds[s] if s<len(thresholds) else B+1
    def ceildiv(x,q):
        return (x+q-1)//q
    def model(a,b):
        m=max(a,b)
        active=[j for j in range(2,min(a,b)+1) if delay(j)<m]
        common=m**len(active)
        factor=common
        raw=0
        for i in range(min(a,b)+1):
            if i in active:
                factor=factor//m*delay(i)
            raw+=weights[i]*factor*comb(a,i)*comb(b,i)
        answer=ceildiv(raw,den*common)
        for x,y in ((a,b),(b,a)):
            for s in range(1,max(x,y,M)+1):
                mass=E(min(x,s),y)
                answer=max(answer,P(a,b)+ceildiv(mass,1 if s<=M else 1<<(s*s)))
                answer=max(answer,P(a,b)+E(min(x,s),max(0,y-delay(s))))
        return answer
    table=[[model(a,b) for b in range(B+1)] for a in range(B+1)]
    strip=pascal=joins=sandwich=0
    for a,row in enumerate(table):
        for b,value in enumerate(row):
            assert value==table[b][a] and value<=U(a,b)
            if min(a,b)<=M:
                assert value==U(a,b)
                strip+=1
            if a and b:
                assert value<=table[a-1][b]+row[b-1]
                assert value>=table[a-1][b]+b and value>=row[b-1]+a
                pascal+=1
                joins+=2
            if a>0 and b>=delay(a):
                assert U(a,b-delay(a))+a*delay(a)<=value
                sandwich+=1
    return dict(donor="U(a,b)=binomial(a+b,a), a Pascal test array",maximum_degree=B,
        unchanged_strip_width=M,exact_strip_cells=strip,pascal_cells=pascal,join_inequalities=joins,
        delayed_lower_comparisons=sandwich,diagonal_last=str(table[-1][-1]))

if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
