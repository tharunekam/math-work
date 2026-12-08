"""Certify proposed Jacobian relations by rational functions with the prescribed zero divisors."""
import argparse,gzip,json,math,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from half_classes import half,registry
from genus_two_intersections import sqrtq
from pade_exact import divide,ev,monic,mul,plus,scale,trim
from transpose_search import rational_square

def mod(a,b):return divide(a,b)[1]
def inverse(a,q):
    # Each residue field has degree one or two.
    a=mod(a,q)
    if len(a)==1:return [F(1)/a[0]]
    assert len(q)==3 and len(a)==2
    conj=[a[0]-q[1]*a[1],-a[1]];z=mod(mul(a,conj),q);assert len(z)==1
    return scale(conj,F(1)/z[0])
def factors(u):
    if len(u)==2:return [u]
    d=u[1]**2-4*u[0]
    if not rational_square(d):return [u]
    s=sqrtq(d);return [[(u[1]+s)/2,F(1)],[(u[1]-s)/2,F(1)]]
def function_for(f,terms):
    groups=Counter();N=0
    for u,v,k in terms:
        if not k:continue
        N+=(len(u)-1)*abs(k)
        for qq in factors(u):
            vv=mod(v if k>0 else scale(v,-1),qq);groups[tuple(qq),tuple(vv)]+=abs(k)
    na=N//2+1;nb=max(0,(N-5)//2+1);A=[];checks=[]
    for (qq,vv),m in groups.items():
        q=list(qq);y=list(vv);pw=q[:];fm=mod(f,q)
        if not fm:assert not y and m==1
        elif m>1:
            iz=inverse(scale(y,2),q)
            for _ in range(1,m):
                z,rem=divide(plus(f,mul(y,y),-1),pw);assert not rem
                y=plus(y,mul(pw,mod(mul(z,iz),q)));pw=mul(pw,q)
        assert not mod(plus(f,mul(y,y),-1),pw)
        cols=[mod([F(0)]*j+[F(1)],pw) for j in range(na)]+[mod([F(0)]*j+y,pw) for j in range(nb)]
        for h in range(len(pw)-1):
            r=[v[h] if h<len(v) else F(0) for v in cols];den=math.lcm(*(z.denominator for z in r));A.append([int(z*den) for z in r])
        checks.append((pw,y))
    assert len(A)==N
    null=DomainMatrix.from_list(A,ZZ).nullspace().to_list();assert len(null)==1
    w=list(map(int,null[0]));d=math.gcd(*w);w=[v//d for v in w]
    if next(x for x in w if x)<0:w=[-x for x in w]
    a,b=trim(w[:na]),trim(w[na:]);pole=max(2*(len(a)-1) if a else -10,5+2*(len(b)-1) if b else -10);assert pole==N
    for pw,y in checks:assert not mod(plus(a,mul(b,y)),pw)
    return N,a,b
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['base','ordinary','higher','rank','out']:ap.add_argument('--'+k,type=Path,required=True)
    o=ap.parse_args();start=time.monotonic();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);H=json.loads(o.ordinary.read_bytes())['certificates'];R=json.loads(o.higher.read_bytes())['certificates'];r5={u['chart']:F(u['extra']) for u in json.loads(o.rank.read_bytes())['rows']};degree=Counter();raw=sha256();n=0
    work=[[i,t,ex,0,tor] for i,t,ex,tor in H]+R
    with Path(str(o.out)+'.functions.jsonl.gz').open('wb') as wr,gzip.GzipFile(filename='',fileobj=wr,mode='wb',mtime=0) as ar:
        for i,ts,ex,k,tor in work:
            g=G[i];c=[F(x*x) for x in g['roots']];f=monic([-z for z in c]);rs=sorted(g['known']);terms=[]
            for t,h in zip(rs,ex):
                if h:
                    u,e,_=half(t,c);terms.append((u,mod(e,u),h))
            x=F(ts);terms.append(([-x,F(1)],[sqrtq(ev(f,x))],-1))
            if k:
                x=r5[i];terms.append(([-x,F(1)],[sqrtq(ev(f,x))],k))
            terms.extend(([c[j],F(1)],[],1) for j in tor)
            N,a,b=function_for(f,terms);line=(json.dumps([i,ts,N,list(map(str,a)),list(map(str,b))],separators=(',',':'))+'\n').encode();ar.write(line);raw.update(line);degree[N]+=1;n+=1
    res=dict(checked=n,degree_histogram=degree,functions_sha256=raw.hexdigest(),ordinary_sha256=sha256(o.ordinary.read_bytes()).hexdigest(),higher_sha256=sha256(o.higher.read_bytes()).hexdigest(),seconds=time.monotonic()-start);Path(str(o.out)+'.json').write_text(json.dumps(res,indent=2)+'\n');print(res,flush=True)
if __name__=='__main__':main()
