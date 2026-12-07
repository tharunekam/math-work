import json, math, pathlib, functools
from sympy import factorint
def read(i):
    return json.loads(pathlib.Path(f'group-{i}.json').read_text())
proofs={}
@functools.lru_cache(None)
def certified(n):
    if n<1000000:
        assert n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
        return
    f=facts(n-1);record=[]
    for p,e in f.items():
        for a in range(2,2000):
            if pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//p,n)-1,n)==1:
                record.append([str(p),e,a]);break
        else: raise ArithmeticError(n)
    proofs[str(n)]=record
@functools.lru_cache(None)
def facts(n):
    f={int(p):int(e) for p,e in factorint(n).items()}
    assert math.prod(p**e for p,e in f.items())==n
    for p in f: certified(p)
    return f
def close(i):
    s=read(i);a,b,c=map(int,s['abc']);p=c*(b-a);q=b*(c-a);g=math.gcd(p,q);p//=g;q//=g
    terminal=[]
    for n,d,cap in s['unresolved']:
        n=int(n);d=int(d);f=facts(n).copy()
        for p0,e in facts(n-p*d).items():f[p0]=f.get(p0,0)+e
        divs=[1]
        for p0,e in f.items():divs=[u*p0**k for u in divs for k in range(e+1)]
        possible=0;hits=[]
        for z in divs:
            if z>=n or (n-z)%(p*d):continue
            k=(n-z)//(p*d)
            if k<2 or k*q*d>=n:continue
            possible+=1
            u=n-k*q*d
            if (k*(n-p*d))%z or (k*(n-q*d))%u:continue
            v=k*(n-p*d)//z;w=k*(n-q*d)//u;y=math.isqrt(k*v*w)
            if y*y==k*v*w:
                x=math.gcd(k-1,math.gcd(v-1,w-1));hits.append([[str((v0-1)//x) for v0 in (k,v,w)],str(x),str(y)])
        terminal.append({'n':str(n),'tests':len(divs),'possible':possible,'actual':hits})
    return dict(s,terminal=terminal)
out={'rows':[close(i) for i in range(21)],'primality':proofs}
pathlib.Path('half-groups.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print([(r['abc'],r['terminal']) for r in out['rows'] if r['terminal']])
