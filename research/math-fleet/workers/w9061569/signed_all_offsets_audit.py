#!/usr/bin/env python3
from fractions import Fraction as F
import json

def check(t):
    assert t>=328000 and t%5==0
    n0=t*t+28*t//5;n=10*((n0+9)//10);r=n-n0
    assert 0<=r<=9
    low,mid,high=n//10,n//2,2*n//5
    assert low+mid+high==n
    mu=F(low*t+mid*(t+2)+high*(t+4),n)
    assert mu==t+F(13,5) and (mu*n).denominator==1 and (mu*n)%2==0
    assert (t+4)*(t-1)<=n-1
    V=sum(count*(degree-mu)**2 for count,degree in [(low,t),(mid,t+2),(high,t+4)])
    K=n-2-t*(t-2)
    assert V==F(41*n,25) and K<=8*t
    assert n-1-(t+4)*(mu-1)==r-F(37,5)<=2
    assert K*V/high<=F(t*t,10000)
    S=4*high-low;U=4*high*(t+4)-low*t;Q=16*high*(t+3)+low*(t-1)
    assert F(S,n)==F(3,2) and F(U,n)==F(3*t,2)+F(32,5) and F(Q,n)==F(13*t,2)+F(191,10)
    cap=F(4,5)+F(t,250)
    signed_gap=F(U*U,n*n)-(F(S*S,n)+F(Q,n)+8*cap)
    assert signed_gap>=F(17*t,250)-F(479,100)>0
    tau=t+F(16,9)
    dual=tau*tau+mid*F(2,9)**2/(t+1)+high*F(20,9)**2/(t+3)
    slack=n-dual
    assert slack==F(405*r*t*t+810*r*t+385*r+18*t**3-3334*t*t-7284*t-3840,405*(t+1)*(t+3))>0
    assert (t+1)**2<=n<(t+3)**2
    return {'t':t,'N':n,'r':r,'signed_gap':str(signed_gap),'waterfill_slack':str(slack)}

if __name__=='__main__':
    ts=list(range(328000,329000,5))+[10**i for i in range(6,13)]
    for t in ts:check(t)
    h2_count=0
    for c in range(101):
        for j in range(20):
            t=328000+10*j+(5 if c%2 else 0);k=t-c
            assert k>0 and k%2==0 and t>=k
            n=check(t)['N'];assert (k+c+1)**2<=n<(k+c+3)**2
            h2_count+=1
    print(json.dumps({'finite_profiles_checked':len(ts),'offset_order_checks':h2_count,'offsets':101,'examples':[check(t) for t in [328000,328005,328010,10**6,10**9]],'passed':True},sort_keys=True,indent=2))
