import json
from math import gcd, isqrt, lcm
W = 360360
M = 2730656728800
P = 84650358592800
L = 50678171
R = [14471,47591,63971,75311,91691,150551,166931,178271,194651,227771,244151,255491,271871,330731,347111,358451]
def tau(n):
    ans=1; p=2
    while p*p<=n:
        e=1
        while n%p==0: n//=p; e+=1
        ans*=e; p+=1
    return ans*(2 if n>1 else 1)
def endpoint(a,e,m):
    return (17*pow(30*a,e,m)+2*pow(a,4,m)-2)%m
units=[a for a in range(W) if gcd(a,W)==1]
wheel=[a for a in units if endpoint(a,(a-1)%60+60,W)==0]
crt=[a for a in units if a%4==3 and a%9==8 and a%5==1 and a%7 in (2,5) and a%11 in (5,6) and a%13 in (2,11)]
assert wheel==crt==R
r17=[a for a in range(1,17) if (2*a**4-2)%17 in (0,11,13,14,15,16)]
assert r17==[1,2,4,8,9,13,15,16]
rows31=[endpoint(a,10,31) for a in range(1,31)]
bad31=[a for a in range(1,31) if rows31[a-1] in (3,8,10,16)]
assert bad31==[2,6,11,13,14,17,18,20,25,29]
assert [a for a in range(1,31) if rows31[a-1]==30]==[9,22]
assert [a for a in range(1,31) if rows31[a-1]==14]==[12,19]
lifts={}
for e in (2,6):
    lifts[str(e)]=[a for a in range(289) if a%17 in (2,8,9,15) and (17*pow(30*a,e,289)+2*a**4-32)%289==0]
assert lifts=={'2':[15,144,145,274],'6':[8,19,270,281]}
assert [a for a in range(25) if a%5==1 and (a**4-16)%25==0]==[11]
assert gcd(L,P)==1 and all(L%d for d in range(2,isqrt(L)+1))
assert P==31*M
assert lcm(8,18,20,6,10,12,272,18,22,30) and P%lcm(8,18,20,6,10,12,272,18,22,30)==0
N=endpoint(L,L-1,M); cut=2*tau(M)
assert N==2555650056960 and cut==13824
assert all(2*tau(gcd(N-j,M))<=j+2 for j in range(1,cut))
assert endpoint(L,L-1,31)==30 and N%17==13
assert tau(30*17*31)==32 and 17*570**18>(30*17*31)**2+30
assert 2*tau(16*31)==20 and 2*tau(3*31)==8 and 2*tau(8*31)==16 and 2*tau(10*31)==16
assert all(2*tau(a*p)>k+2 for a,k,ps in [(434,14,[2,7,31]),(930,30,[2,3,5,31]),(510,30,[2,3,5,17])] for p in ps)
print(json.dumps({'wheel_units':len(units),'wheel':wheel,'mod17_survive':r17,'mod31_values':rows31,'mod31_bad':bad31,'lift17':lifts,'seed':L,'trial_divisors':isqrt(L)-1,'modulus':M,'period':P,'endpoint_residue':N,'paired_shifts_checked':cut-1,'actual_bad_shift':30,'actual_lower':64,'budget':32},sort_keys=True))
