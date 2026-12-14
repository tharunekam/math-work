"""Standalone Lucas certificates for the G94 exact indexed minima."""
import collections, json, math, sys
from pathlib import Path
TARGETS=tuple(int(x.split()[1]) for x in Path("primary.log").read_text().splitlines() if x.startswith("minimum "))
assert TARGETS
EXPECTED=int(next(x.split()[7] for x in Path("primary.log").read_text().splitlines() if x.startswith("targets ")))
BASES=(2,3,5,7,11,13,17,19,23,29,31,37,41)
def residuals(n):
    f=[0,1]
    while f[-1]<=n: f.append(f[-1]+f[-2])
    c=[]; t=1
    while True:
        v=math.comb(2*t,t)//(t+1)
        if v>n: break
        c.append(v); t+=1
    return collections.Counter(n-a-b for a in f[2:] for b in c if n-a-b>=3)
def small_primes():
    ps=[]
    for n in range(2,4094):
        if all(n%p for p in ps if p*p<=n): ps.append(n)
    return ps
PS=small_primes()
def screen(n):
    if n%2==0:return 'even'
    if any(n!=p and n%p==0 for p in PS):return 'divisor'
    if any(pow(b,n-1,n)!=1 for b in BASES if b<n):return 'fermat'
    return None
def generate():
    from sympy import factorint,isprime
    cert={}; comp={}
    def prove(n):
        if n==2 or str(n) in cert:return
        fac={int(p):int(e) for p,e in factorint(n-1).items()}
        assert math.prod(p**e for p,e in fac.items())==n-1
        for p in fac:prove(p)
        for a in range(2,n):
            if pow(a,n-1,n)==1 and all(math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in fac):break
        else:raise ValueError(n)
        cert[str(n)]=[a,sorted(fac.items())]
    for n in TARGETS:
        for p in residuals(n):
            if screen(p) is not None:continue
            if isprime(p):prove(p)
            else:
                d=int(next(iter(factorint(p))))
                assert 1<d<p and p%d==0
                comp[str(p)]=d
    Path('lucas.json').write_text(json.dumps({'nodes':cert,'composite':comp},sort_keys=True,separators=(',',':'))+'\n')
def verify():
    data=json.loads(Path('lucas.json').read_text());cert=data['nodes'];comp=data['composite'];checked={2}
    def prove(n):
        if n in checked:return
        assert n>2 and n%2==1
        a,fac=cert[str(n)]
        assert 1<a<n and len(set(p for p,e in fac))==len(fac)
        assert all(2<=p<n and e>=1 for p,e in fac)
        assert math.prod(p**e for p,e in fac)==n-1
        for p,e in fac:prove(p)
        assert pow(a,n-1,n)==1
        assert all(math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p,e in fac)
        checked.add(n)
    used_comp=set()
    for n in TARGETS:
        rs=residuals(n); tally=collections.Counter(); winners=[]
        for p,w in sorted(rs.items()):
            k=screen(p)
            if k is None:
                if str(p) in comp:
                    d=comp[str(p)];assert 1<d<p and p%d==0;used_comp.add(str(p));k='extra_divisor'
                else:prove(p);k='prime';winners.append((n-p,w))
            tally[k]+=1
        indexed=sum(w for h,w in winners)
        assert indexed==EXPECTED
        print(json.dumps({'n':str(n),'pairs':sum(rs.values()),'distinct':len(rs),'classified':dict(tally),'indexed':indexed,'prime_shifts':[[str(h),w] for h,w in sorted(winners)]},sort_keys=True))
    assert checked-{2}==set(map(int,cert)) and used_comp==set(comp)
    print('Lucas nodes',len(checked)-1,'base 2','extra composite divisors',len(comp))
if __name__=='__main__':
    assert len(sys.argv)==2 and sys.argv[1] in ('generate','verify')
    if sys.argv[1]=='generate':generate()
    verify()
