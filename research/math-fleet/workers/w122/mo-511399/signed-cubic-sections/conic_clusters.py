"""Runge functions integral on Pell parameters for two conjugate branches of scale 1/g."""
from math import isqrt,lcm
import json,sys
from flint import fmpq,fmpq_mat,fmpz_mat
from conic_branches import P,Q,G,root,trim,sign_at_endpoint,isolate,evaluate,known
from conic_divisors import pell,marks,hval,g0
from conic_sections import mult

def remainder_monic(A,B):
    out=A.copy()
    while len(out)>=len(B):
        v=out[-1];off=len(out)-len(B)
        for j,b in enumerate(B):out[off+j]-=v*b
        assert not out[-1];out.pop()
    return out+[Q([])]*(len(B)-1-len(out))
def quotient_monic(A,B):
    out=A.copy();quo=[Q([])]*(len(A)-len(B)+1)
    while len(out)>=len(B):
        off=len(out)-len(B);c=out[-1];quo[off]=c
        for j,b in enumerate(B):out[off+j]-=c*b
        assert not out.pop()
    return quo,out
def variables(p):return [p[i] for i in range(2)]
def aux(H,edge,d=4):
    e=edge['min_order'][0];U=[]
    for i,p in enumerate(H):
        power=e+i
        if power>0:
            q,r=divmod(Q(p),G**power);assert not r
        else:q=Q(p)*G**(-power)
        U.append(q)
    coeff=edge['factors'][0]['coefficients']
    B=[Q([fmpq(a),fmpq(b)]) for a,b in coeff];assert B[-1]==1 and len(B)==3
    V,R=quotient_monic(U,B);assert all(not (f%G) for f in R)
    one=Q([1]);m=Q([0,1]);small=([one],[m],[Q([]),one],[Q([]),m])
    def fieldvec(A):return [z for p in A for z in variables(p%G)]
    cols=[fieldvec(remainder_monic(mult(V,z),B)) for z in small];M=fmpq_mat(list(map(list,zip(*cols)))).inv()
    for k in range(1,d+1):
        R=remainder_monic(U,B);r=[]
        for p in R:
            a,b=divmod(p,G**k);assert not b;r.append(a)
        c=M*fmpq_mat([[z] for z in fieldvec(r)])
        B[0]+=Q([c[0,0],c[1,0]])*G**k;B[1]+=Q([c[2,0],c[3,0]])*G**k
    assert all(not (p%(G**(d+1))) for p in remainder_monic(U,B))
    columns=[];ids=[]
    for j in range(3):
        for i in range(2*(d-j)+1):
            A=[Q([])]*j+[m**i]
            R=remainder_monic(A,B)
            columns.append([p[k] for z in R for p in [z%(G**(d+1))] for k in range(2*d+2)])
            ids.append((j,i))
    eqs=[]
    for r in zip(*columns):
        den=lcm(*[int(c.q) for c in r]);eqs.append([int(c*den) for c in r])
    ker,num=fmpz_mat(eqs).nullspace();assert num
    ps=[P() for _ in range(3)]
    for a,(j,i) in enumerate(ids):ps[j]+=P([0,1])**i*ker[a,0]
    common=0
    from math import gcd
    for p in ps:
        for z in p.coeffs():common=gcd(common,int(z))
    ps=[p//common for p in ps]
    assert any(ps) and all(not (p%(G**(d+1))) for p in remainder_monic(list(map(Q,ps)),B))
    for i,p in enumerate(ps):assert p.degree()<=2*(d-i)
    return ps
def prem(A,B):
    a=A.copy();cnt=0
    while len(a)>=len(B):
        k=len(a)-len(B);lc=a[-1];a=[p*B[-1] for p in a]
        for i,p in enumerate(B):a[k+i]-=lc*p
        trim(a);cnt+=1
    if cnt%2:a=[p*B[-1] for p in a]
    return a
def normalize(A):
    if not A:return [],0
    g=A[0]
    for p in A[1:]:g=g.gcd(p)
    sign,B=sign_at_endpoint(g)
    return [sign*(p//g) for p in A],B
def chain(H,Q0):
    start=prem(Q0,H);start,B=normalize(start)
    seq=[H]
    if start:seq.append(start)
    while len(seq)>=2:
        nxt=prem(seq[-2],seq[-1])
        if not nxt:break
        nxt,bb=normalize([-z for z in nxt]);B=max(B,bb);seq.append(nxt)
    for v in seq:
        assert v[-1];_,bb=sign_at_endpoint(v[-1]);B=max(B,bb)
    return seq,B
def variation(seq,N,D):
    vals=[];B=0
    for v in seq:
        if D is None:sg,bb=sign_at_endpoint(v[-1])
        else:sg,bb=sign_at_endpoint(evaluate(v,Q(N),Q(D)))
        if sg:vals.append(sg)
        B=max(B,bb)
    return sum(a!=b for a,b in zip(vals,vals[1:])),B
def query(H,F):
    deriv=[i*H[i] for i in range(1,len(H))]
    seq,B=chain(H,mult(deriv,F));a,ba=variation(seq,1,2);b,bb=variation(seq,1,g0*g0);c,bc=variation(seq,1,None)
    return a-b,b-c,max(B,ba,bb,bc),len(seq[-1])
def runrow(H,edges,fam):
    d=4;e=next(v for v in edges if v['slope']==[1,1])
    ps=aux(H,e,d)
    N=[p*g0**j for j,p in enumerate(ps)]
    sq=mult(N,N);test=[-(32**(2*d))*p for p in sq];test[0]+=g0**(2*d)
    count,large,B,_=query(H,[P([1])])
    val,_,bb,deg=query(H,test);B=max(B,bb);assert count==val and deg==1
    disjoint,bb=chain(H,trim(N.copy()));B=max(B,bb);assert len(disjoint[-1])==1
    assert sign_at_endpoint(evaluate(H,Q([1]),G**2))[0]
    _,bc=sign_at_endpoint(evaluate(H,Q([1]),G**2));B=max(B,bc)
    bands=0
    for edge in edges:
        if edge['slope']!=[5,1]:continue
        for f in edge['factors']:
            if f['degree']!=1 or f['multiplicity']!=1:continue
            band=isolate(H,edge,f)
            if not band:continue
            y,D,w,bb,exact,b=band
            sg,bc=sign_at_endpoint((y-w*D)*G**2-D)
            if sg*(-1)**5<=0:continue
            B=max(B,bb,bc);bands+=1
            if exact:assert known(y,D,fam) and not b
    assert large==bands
    pts=pell(B);height=max(p.degree() for p in H);hits=[]
    for u,v,delta,t,s in pts:
        p=P([hval(z,u,v,height) for z in H]);assert p
        for x,exp in p.roots():
            if x>0 and int(x) not in marks(t,s):hits.append([t,int(x)])
    return dict(d=d,auxiliary=[[int(c) for c in p.coeffs()] for p in ps],cluster_count=count,large_count=large,cutoff=B,finite_parameters=len(pts),new_positive=hits)
def run(n):
    def read(f):return json.loads((root/f).read_bytes())
    rows=read(f'five-conic-residuals-{n}.json');edges=dict(read(f'five-conic-newton-{n}.json'));fam=read('five-conic-family.json')
    params=[*range(2,14),80,81,84,85,86,87,88,89,90,91] if n==5 else list(range(4,28))
    path=root/f'five-conic-cluster-{n}.jsonl';done={r['id'] for r in map(json.loads,path.read_text().splitlines())} if path.exists() else set()
    with path.open('a') as out:
        for i in params:
            if i in done:continue
            H=list(map(P,rows[i]['residual']));r=runrow(H,edges[i],fam)
            print(i,r['cluster_count'],r['large_count'],r['finite_parameters'],r['new_positive'],flush=True)
            out.write(json.dumps(dict(id=i,**r),separators=(',',':'))+'\n');out.flush()
if __name__=='__main__':run(int(sys.argv[1]))
