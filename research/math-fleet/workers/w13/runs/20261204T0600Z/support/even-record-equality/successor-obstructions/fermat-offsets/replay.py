from math import gcd, isqrt, prod
import json, sys
D = {5:[641],6:[274177],7:[59649589127497217],8:[1238926361552897],9:[2424833,7455602825647884208337395736200454918783366342657],10:[45592577,6487031809,4659775785220018543264560743076778192897],11:[319489,974849,167988556341760475137,3560841906445833920513]}
def split(i):
    f=(1<<(1<<i))+1
    ds=D.get(i,[])
    m=prod(ds)
    assert f%m==0 and f//m>1
    return ds+[f//m]
def check_chain(xs):
    total=1
    for x in xs:
        assert x>1 and gcd(total,x)==1
        total*=x
    return total
base=[x for i in range(12) for x in split(i)]
assert len(base)==25 and check_chain(base)==(1<<4096)-1
cases=[]
for t in (12,13,14):
    for u in (1,3,5,19,31):
        xs=[] if u==1 else [(1<<u)-1]
        I=u.bit_length()-1
        for i in range(t):
            f=(1<<(1<<i))+1
            g=(1<<(u*(1<<i)))+1
            assert g%f==0
            xs.extend(split(i))
            if u>1 and i>=I:
                assert gcd(f,u)==1 and g//f>1 and gcd(f,g//f)==1
                xs.append(g//f)
        count=t+13+(1+max(0,t-I) if u>1 else 0)
        assert len(xs)==count
        assert ((1<<(u*(1<<t)))-1)%check_chain(xs)==0
        cases.append([t,u,count])
M=765765
assert pow(2,120,M)==1
families=[]
for u,p in ((1,478603),(19,1012106377)):
    assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
    for h in range(20):
        t=12+120*h
        a=u*(1<<t)
        assert (pow(2,a,M)*p+2*a)%M==0 and a%120==(u*4096)%120 and a%32==0
        count=t+13+(1+max(0,t-(u.bit_length()-1)) if u>1 else 0)
        assert (1<<count)>2*a+p+2
    t=12; a=u*(1<<t); count=t+13+(1+max(0,t-(u.bit_length()-1)) if u>1 else 0)
    families.append(dict(u=u,p=p,a=a,factor_count=count,lower=1<<count,budget=2*a+p+2))
print(json.dumps(dict(base_factor_count=len(base),chain_cases=cases,progressions_checked=40,families=families),sort_keys=True))
