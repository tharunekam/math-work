"""Independent rational audit of the bound records (no SymPy or NumPy)."""
from fractions import Fraction as Q
from math import gcd,lcm,isqrt
import json

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def power(a,e):
    c=[Q(1)]
    for _ in range(e):c=mul(c,a)
    return c

def trunc(a,n):return (a+[Q(0)]*n)[:n]
def subtract(a,b):
    n=max(len(a),len(b));return [x-y for x,y in zip(trunc(a,n),trunc(b,n))]
def trim(a):
    while len(a)>1 and not a[-1]:a.pop()
    return a

def derivative(a):return [i*a[i] for i in range(1,len(a))]
def abs_tail(a,z):return sum(abs(a[-1-i])/Q(z)**i for i in range(1,len(a)))

def candidates():
    result=set()
    for k in range(3,31):
        N=lcm(*range(1,k+1))//k
        # Factor N by trial division and generate its divisors independently.
        div=[1];v=N;p=2
        while p*p<=v:
            if v%p==0:
                old=div[:];q=1
                while v%p==0:
                    v//=p;q*=p;div.extend(q*d for d in old)
            p+=1
        if v>1:div+= [v*d for d in div[:]]
        for e in range(2,k+1):
            if k%e or any(e%q==0 for q in range(2,isqrt(e)+1)):continue
            roots={}
            for d in div:
                l,h=0,1
                while h**e<=d:h*=2
                while l+1<h:
                    m=(h+l)//2
                    if m**e<=d:l=m
                    else:h=m
                if l**e==d:roots[d]=l
            for a in roots:
                for b in roots:
                    if a<b and gcd(a,b)==1 and N%(a*b)==0:result.add((k,a,b))
    return result

def audit(row):
    k,a,b,e,u,v,z,cap,D,h=(row[s] for s in ('k','a','b','e','u','v','z','cap','denominator','error_power'))
    d=k//e
    assert k%e==0 and a==v**e and b==u**e and gcd(a,b)==1
    # Reciprocal polynomial F(z)/z^k, expanded in s=1/z.
    f=[Q(1)]
    for i in range(1,k+1):f=mul(f,[Q(1),Q(-(k+1-2*i))])
    g=f[:];g[0]-=1
    # Binomial expansion (1+g)^(1/e), truncated after s^d.
    Hrev=[Q(1)]+[Q(0)]*d;gpower=[Q(1)];coef=Q(1)
    for j in range(1,d+1):
        gpower=trunc(mul(gpower,g),d+1);coef*= (Q(1,e)-j+1)/j
        Hrev=[x+coef*y for x,y in zip(Hrev,gpower)]
    H=Hrev[::-1];F=f[::-1]
    R=trim(subtract(F,power(H,e)))
    A=trim(subtract(mul(derivative(F),H),[e*x for x in mul(F,derivative(H))]))
    assert z>=2*k and H[-1]==1 and D==lcm(*(x.denominator for x in H))
    assert any(R) and len(R)-1<=k-d-1 and h==k-d-(len(R)-1)
    assert any(A) and abs_tail(A,z)<abs(A[-1])
    c=min(1-abs_tail(H,z),(1-Q(k-1,z))**d)
    U=abs(R[-1])+abs_tail(R,z)
    E=Q(D*(u+v))*U/(e*c**(e-1))
    assert c==Q(row['c']) and U==Q(row['U']) and E==Q(row['error_constant'])
    assert c>0 and cap>=z and (cap+1)**h>E

rows=json.load(open('result.json'))
assert len(rows)==len({(r['k'],r['a'],r['b']) for r in rows})
assert {(r['k'],r['a'],r['b']) for r in rows}==candidates()
for r in rows:audit(r)
# Compare independent exhaustive terminal output to Python modular sieve.
lines=open('independent.log').read().splitlines()
expected=[]
for r in rows:
    if 'terminal' not in r:continue
    k,a,b,cap=(r[s] for s in ('k','a','b','cap'))
    t=r['terminal'];N=(cap-k-1)//2+1
    expected.append(f'{k} {a} {b} {cap} :'+''.join(f' {x},{y}' for x,y in t['matches'])+f' ; {N} earlier starts')
    assert N==t['checked_centers'] and not t['disjoint']
assert lines==expected
print(f'PASS: {len(rows)} exact rational bound audits; {len(lines)} exhaustive terminal comparisons; {sum(r["terminal"]["checked_centers"] for r in rows if "terminal" in r)} earlier starts')
