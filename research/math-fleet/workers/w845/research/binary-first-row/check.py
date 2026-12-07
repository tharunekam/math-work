"""Check the displayed sharp examples with integer coefficients."""
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent

def check_case(path):
    header, raw, signed = path.read_text().splitlines()
    tokens = header.split()
    family, d, n = tokens[1], int(tokens[3]), int(tokens[-1])
    a = [1]+[{"-":-1,"+":1}[s] for s in raw]
    c = [1]+[{"-":-1,"+":1,"0":0}[s] for s in signed]
    assert len(a)==len(c)==n+1
    r=[1]+[0]*n
    for w in range(1,10):
        for j in range(w,n+1):
            r[j]^=r[j-w]
    assert [abs(x) for x in c]==r
    # Form C/F and Euler-peel the quotient. At n, after all earlier
    # Euler factors were removed, exponent is its coefficient at n.
    quot=[]
    for j in range(n+1):
        quot.append(c[j]-sum(a[i]*quot[j-i] for i in range(1,j+1)))
    for j in range(1,n+1):
        b=quot[j]
        assert not b or gcd(j,210)>1
        if b:
            # Remove (1+b*x^j) rather than its Euler power. Its higher
            # terms are all at multiples of j, which preserves rough support.
            for k in range(j,n+1):quot[k]-=b*quot[k-j]
    assert quot==[1]+[0]*n
    rho=[(1-a[2*j]*a[2*j+1])//2 for j in range((n+1)//2)]
    assert rho[0]==0
    def degree(vals):
        v=list(vals)
        for p in range((len(v)-1).bit_length()):
            for k in range(len(v)):
                if k&(1<<p):v[k]^=v[k^(1<<p)]
        return max((i.bit_count() for i,b in enumerate(v) if b),default=0)
    if family=="period":
        assert any(all(x==rho[i%t] for i,x in enumerate(rho)) for t in range(1,d+1))
    elif family=="walsh":
        assert degree(rho)<=1
    elif family=="anf":
        assert degree([(1-x)//2 for x in a])<=d
    elif family=="difference":
        y=[x^z for x,z in zip(rho,rho[1:])]
        assert any(all(y[i]==(sum(y[i-j-1] for j in range(d) if mask>>j&1)%2)
                       for i in range(d,len(y))) for mask in range(1<<d))
    else:raise ValueError(family)
    if family=="anf" and d==3:
        cap=38
        def ghosts(row):
            g=[0]
            for j in range(1,cap+1):
                g.append(j*row[j]-sum(row[k]*g[j-k] for k in range(1,j)))
            return g
        first,full=ghosts(a),ghosts(c);res=[y-x for x,y in zip(first,full)]
        aw=[[1]+[0]*cap for _ in range(10)]
        gw=[[0]*(cap+1) for _ in range(10)]
        best=0
        def walk(n):
            nonlocal best
            ws=[w for w in range(2,10) if n%w==0]
            off=[]
            for w in ws:
                m=n//w
                off.append(-sum(aw[w][i]*gw[w][m-i] for i in range(1,m)))
            delta=res[n]-sum(w*v for w,v in zip(ws,off))
            if delta%n or abs(delta)>n*len(ws):return
            for mask in range(1<<len(ws)):
                if 2*mask.bit_count()-len(ws)!=delta//n:continue
                for j,(w,v) in enumerate(zip(ws,off)):
                    m=n//w;aw[w][m]=1 if mask>>j&1 else -1
                    gw[w][m]=v+m*aw[w][m]
                best=max(best,n)
                if n<cap:walk(n+1)
        walk(1)
        assert best==37,best
        print("Cubic witness signed-factor completion ends at",best)
    print(family,d,n,"exact projected witness")

for file in sorted(HERE.glob("primary-*.txt")):
    check_case(file)
