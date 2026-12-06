"""Replay without SymPy, primality black boxes, or reliance on MR completeness."""
import json, math
from collections import Counter
from pathlib import Path
j=json.loads(Path('minima-cert.json').read_text());nodes=j['lucas_nodes'];checked={2}
def lucas(p):
    if p in checked:return
    assert p>2 and p%2==1
    a=nodes[str(p)]['a'];fs=nodes[str(p)]['factors']
    assert 1<a<p and all(2<=q<p and e>=1 for q,e in fs)
    assert len({q for q,e in fs})==len(fs)
    assert math.prod(q**e for q,e in fs)==p-1
    for q,e in fs:lucas(q)
    assert pow(a,p-1,p)==1
    for q,e in fs:assert math.gcd(pow(a,(p-1)//q,p)-1,p)==1
    checked.add(p)
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2);u=a*(2*b-a);v=a*a+b*b
    return (v,u+v) if n%2 else (u,v)
for case in j['cases']:
    n=case['n'];shifts={};s=2
    while fib(s)[0]+4<=n:
        f=fib(s)[0];t=1
        while True:
            c=math.comb(2*t,t)//(t+1);z=f+c
            if z+3>n:break
            shifts.setdefault(z,[]).append([s,t]);t+=1
        s+=1
    assert len(shifts)==case['shift_count']==len(case['codes']);counts=Counter();w=[]
    for (z,st),code in zip(sorted(shifts.items()),case['codes']):
        p=n-z
        if code>0:
            assert 1<code<p and p%code==0;counts['proper_divisor']+=1
        elif code<0:
            a=-code;assert p>2 and p%2==1 and 1<a<p
            d=p-1;k=0
            while d%2==0:d//=2;k+=1
            x=pow(a,d,p);assert x!=1 and x!=p-1
            for _ in range(k-1):x=x*x%p;assert x!=p-1
            counts['strong_composite']+=1
        else:
            assert p>2 and p%2==1;lucas(p);counts['prime']+=1;w.append({'p':p,'shift':z,'pairs':st})
    assert w==case['witnesses'] and len(w)==case['distinct'] and sum(len(x['pairs']) for x in w)==case['registered']
    print(n, 'exact',case['registered'],dict(counts))
assert checked-{2}==set(map(int,nodes))
print('all four exact certificates verified; Lucas nodes including 2:',len(checked))
