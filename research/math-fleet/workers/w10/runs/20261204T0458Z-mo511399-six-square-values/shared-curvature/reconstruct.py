"""Identities, exact integer tests, and finite signed-divisor free-sixth completion."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import prod,gcd,isqrt
from pathlib import Path
import json,sys
D0=Path(__file__).resolve().parent
def data(a):
    S=sum(a);H=sum(x*y for x,y in combinations(a,2));return S,H,prod(a),S*S-4*H
def fractions(a,b):
    S,H,P,K=data(a);T,J,R,K2=data(b);d=R-P;s=T-S;h=H-J
    if not d or not s:return None
    v=F(s,d);u1=F(4*h+s*s,4*d);u2=F(4*h-s*s,4*d)
    A=2*u1+v*v*P;B=u1*u1+2*v-v*v*H;C=2*u1*v+v*v*S
    assert C==F(s*(K2-K),2*d*d)
    return v,u1,u2,A,B,C
def integer_factors(A,B,C):
    """Integer roots of t³−At²+Bt−C, sorted, positive and distinct."""
    for a in range(1,isqrt(C)+1):
        if a*a*a>=C:break
        if C%a or a*a*a-A*a*a+B*a-C:continue
        disc=(A-a)**2-4*(C//a)
        if disc<=0:continue
        k=isqrt(disc)
        if k*k==disc and (A-a-k)%2==0:
            b=(A-a-k)//2;c=A-a-b
            if 0<a<b<c and a*b+a*c+b*c==B and a*b*c==C:return (a,b,c)
def check(Avals,Bvals,stats,results):
    S,H,P,K=data(Avals);T,J,R,K2=data(Bvals);d=R-P;s=T-S
    if d==0 or s==0:return
    f2=d*d;cn=s*(K2-K)
    if cn<12*f2 or cn%(2*f2):return
    C=cn//(2*f2);stats['positive_integral_C']+=1
    h=H-J;m=4*h+s*s;an=m*d+2*P*s*s
    if an<12*f2 or an%(2*f2):return
    A=an//(2*f2);stats['positive_integral_C_A']+=1
    bn=m*m+32*s*d-16*s*s*H
    if bn<176*f2 or bn%(16*f2):return
    B=bn//(16*f2);stats['all_three_positive_integral']+=1
    if A*A<3*B or B*B<3*A*C:return
    stats['newton_bounds']+=1
    disc=A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C
    if disc<=0:
        if disc==0:stats['repeated_root_discriminant']+=1
        return
    stats['three_distinct_positive_real_factors']+=1
    for t in divisors(C):
        if t>A or ((t-A)*t+B)*t!=C:continue
        stats['has_one_or_more_integer_slopes']+=1
        e=C//t;V=3*e*e-2*B*e+A*C
        if V>0 and isqrt(V)**2==V:stats['rational_slope_with_split_2_isogeny']+=1
        break
    if isqrt(disc)**2!=disc:return
    stats['positive_square_discriminant']+=1
    abc=integer_factors(A,B,C)
    if abc:
        assert all(isqrt(prod(c*x+1 for c in abc))**2==prod(c*x+1 for c in abc)for x in [*Avals,*Bvals])
        results.append(dict(abc=abc,left=Avals,right=Bvals))
@lru_cache(maxsize=20000)
def divisors(x):
    assert x>0
    rem=x;ds=[1];p=2
    while p*p<=rem:
        if rem%p==0:
            e=1;old=list(ds)
            while rem%p==0:
                e*=p;rem//=p;ds.extend(v*e for v in old)
        p=3 if p==2 else p+2
    if rem>1:ds+=[rem*v for v in ds]
    return ds

def free(N,lower):
    counts=Counter();found=[];maxz=0;maxw=None;Uzeros=0
    for five in combinations(range(1,N+1),5):
        for r,s in combinations(five,2):
            a=tuple(i for i in five if i!=r and i!=s)
            S,H,P,K=data(a);L=r*s;R=r+s;U=P+L*(R-S);V=(P-L*R)**2-L*L*(4*L+K)
            if U:
                G=abs(U)*gcd(2*P*abs(U),abs(V))
            else:
                Uzeros+=1;assert V!=0
                G=abs(V)
            counts['five_mark_partitions']+=1
            for mag in divisors(G):
                for d in [-mag,mag]:
                    if (P+d)%L:continue
                    z=(P+d)//L
                    if z<=max(five[-1],lower):continue
                    counts['free_integer_candidates']+=1
                    if z>maxz:maxz=z;maxw=[a,[r,s,z]]
                    check(a,(r,s,z),counts,found)
    return dict(five_bound=N,z_strictly_above=lower,counts=dict(counts),Uzero=Uzeros,largest_possible_z=maxz,largest_example=maxw,found=found)

if __name__=='__main__':
    low=[1,12,25];hi=[2,6,20];assert fractions(low,hi)[3:]==(2,1,0)
    a=[3,48,80];b=[8,15,120];v,u1,u2,A,B,C=fractions(a,b)
    alpha=F(19,240)
    assert v==F(1,240) and (A,B,C)==(1+2*alpha,2*alpha+alpha**2,alpha**2)
    for row,u in [(a,u1),(b,u2)]:
        for x in row:assert (1+u*x+v*x*x)**2==1+A*x+B*x*x+C*x**3
    assert integer_factors(14,61,84)==(3,4,7)
    n,lower=map(int,sys.argv[1:])
    result=free(n,lower)
    (D0/'free-sixth-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
