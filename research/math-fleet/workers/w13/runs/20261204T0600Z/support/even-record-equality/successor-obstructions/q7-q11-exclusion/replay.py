from math import gcd
import json
W=360360
units=[a for a in range(1,W) if gcd(a,W)==1]
patterns=[]
for q,b,d in [(7,10,3),(11,6,3),(7,30,4),(11,30,4)]:
    s=units[:]; counts=[]
    for m in (8,9,5,7,11,13):
        s=[a for a in s if (q*pow(b*a,60+(a-1)%60,m)+2*pow(a,d,m)-2)%m==0]
        counts.append(len(s))
    patterns.append([q,b,d,counts])
q7_cubic=[(7*pow(10*a,4,13)+2*pow(a,3,13))%13 for a in range(1,13)]
q11_cubic=[(11+2*pow(a,3,13))%13 for a in range(1,13)]
assert 2 not in q7_cubic and 2 not in q11_cubic
fourth=[]
for q in (7,11):
    solutions=[[a,s] for a in range(1,13) for s in range(13) if (q*s*s+2*a**4)%13==2]
    assert solutions and all(s==0 for a,s in solutions)
    fourth.append([q,solutions])
assert all(p[3][-1]==0 for p in patterns)
assert 7*2**16>(9*17)**2 and all(2*k*k>(k+1)**2 for k in range(17,1000))
print(json.dumps(dict(units=len(units),patterns=patterns,q7_cubic=q7_cubic,q11_cubic=q11_cubic,fourth=fourth,base_size=[7*2**16,(9*17)**2]),separators=(',',':')))
