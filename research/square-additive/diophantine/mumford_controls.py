"""Plant a rational-function interpolation with seven rational points and test both divisor reductions."""
import argparse,itertools,json,math,subprocess
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from genus_two_intersections import multiply
from mumford_search import reduced,extend_jets,divide
from transpose_search import rational_square

def ev(f,x):return sum(v*x**i for i,v in enumerate(f))

def delta(u,b,derivative):
    n=len(u)-1;z=ev(u,b)
    if z:return (-1)**n*z
    d=ev([i*u[i] for i in range(1,n+1)],b);assert d
    return (-1)**(n-1)*d*derivative

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--binary',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);o=ap.parse_args()
    nodes=list(map(F,[1,4,9,16,25,36,49]));L=[F(1)]
    for x in nodes:L=multiply(L,[-x,F(1)])
    g0=F(math.isqrt(int(-L[0])));assert g0*g0==-L[0]
    g=[g0,-L[1]/(2*g0),F(1),F(1)];g2=multiply(g,g)
    W=[a+(g2[i] if i<len(g2) else 0) for i,a in enumerate(L)];f,rem=divide(W,[0,0,F(1)]);assert not rem and len(f)==6
    x=nodes[:6];signed=[ev(g,t)/t for t in x];y=list(map(abs,signed));jets=[[t] for t in y];extend_jets(f,x,y,jets,6)
    assert all(t*t==ev(f,r) for r,t in zip(x,y))
    wire=(' '.join(map(str,[0,len(x),*f,*[u for rt in zip(x,y) for u in rt]]))+'\n').encode()
    raw=subprocess.check_output([o.binary.resolve(),'5','6','13','0'],input=wire)
    hits={(tuple(map(int,line.split()[3:-1])),int(line.split()[-1])) for line in raw.decode().splitlines() if line.startswith('hit ')}
    verified=[]
    for m in [5,6]:
        ind=tuple(range(m));msk=sum(1<<i for i in ind if signed[i]<0)
        if msk&1:msk^=(1<<m)-1
        u,v,roots=reduced(f,x,jets,ind,msk);assert set(roots)==set(nodes[m:]) and (ind,msk) in hits
        assert all(ev(v,t)**2==ev(f,t) for t in roots)
        verified.append(dict(support=m,residual_roots=list(map(str,roots)),reduced_degree=len(u)-1))
    # A branch factor uses the derivative class, including in products with nonbranch factors.
    fs=[F(-9),F(2),F(7),F(12),F(30)];der=math.prod(fs[0]-t for t in fs[1:]);b=fs[0]
    q=multiply([-b,F(1)],[F(-50),F(1)]);assert delta(q,b,der)==der*(F(50)-b)
    st=dict(curve=list(map(str,f)),numerator=list(map(str,g)),denominator=['0','1'],prescribed=list(map(str,nodes)),tests=verified,raw_sha256=sha256(raw).hexdigest());o.out.write_text(json.dumps(st,indent=2)+'\n');print(verified)
if __name__=='__main__':main()
