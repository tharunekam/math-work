import math, json
from fractions import Fraction

cases = [(17,8,0),(17,8,8),(100,24,1),(100,24,25),(401,50,12),(401,50,200),(1000,64,500),(2500,128,120)]
records=[]
for X,B,H in cases:
    direct=set(); changed=set(); t_max=(H*H+B)//X
    checks=0; transformed=0
    for m in range(X|1,2*X+1,2):
        for d in range(-B,B+1):
            if not d or d%2: continue
            N=m*m+d
            for a in range((m-H)|1,m+H+1,2):
                checks+=1
                if N%a==0 and a+N//a!=2*m:
                    direct.add((m,d));break
    for d in range(-B,B+1):
        if not d or d%2:continue
        for t in range(1,t_max+1):
            for l in range(math.isqrt(6*X*t)+1):
                transformed+=1
                num=l*l-t*t+d
                if num%(2*t):continue
                m=num//(2*t)
                if not(X<=m<=2*X and m%2):continue
                a,b=m+t-l,m+t+l
                if a>0 and b>0 and a%2 and b%2 and min(abs(a-m),abs(b-m))<=H:
                    assert a*b==m*m+d
                    changed.add((m,d))
    assert direct==changed,(X,B,H)
    records.append(dict(X=X,B=B,H=H,T=t_max,integer_roots=len({m for m,d in direct}),root_offset_pairs=len(direct),direct_division_checks=checks,transformed_l_checks=transformed))
root_checks=0
for t in range(1,257):
    tau=sum(t%g==0 for g in range(1,t+1))
    hist=[0]*t
    for l in range(t):hist[l*l%t]+=1
    for d in range(-200,201):
        if not d:continue
        R=hist[-d%t]
        assert R*R<=4*tau*tau*math.gcd(t,abs(d))
        root_checks+=1
print(json.dumps(dict(cases=records,root_count_inequalities=root_checks,exit=0),indent=2))
