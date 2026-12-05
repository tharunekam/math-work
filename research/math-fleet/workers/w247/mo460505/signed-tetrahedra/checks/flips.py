from tetrahedra import load_tables
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import json,sys

def rel(bs,third):
    out=[]; index=[]
    for b in bs:
        d={}
        for t in combinations(b,3):
            rows=[s for s in product(range(2),repeat=3) if third[2*t[0]-s[0],2*t[1]-s[1]]==2*t[2]-s[2]]
            d[t]=rows
        out.append(d);index.append({x:j for j,x in enumerate(b)})
    return out,index

def equations(bs,third):
    R,ix=rel(bs,third);n=len(bs);link={};adj=[set() for _ in bs]
    for i,j in combinations(range(n),2):
        m=set(bs[i])&set(bs[j])
        if m:link[i,j]=link[j,i]=next(iter(m));adj[i].add(j);adj[j].add(i)
    def condition(vs):
        A,*rest=vs; outs=[link[A,i] for i in rest]
        modes=[];rhs=1;row=0
        for i,t in zip(rest,outs):
            u,v=[link[i,j] for j in rest if j!=i]; keys=tuple(sorted((t,u,v)))
            rs=R[i][keys]
            if len(rs)!=2:return
            j,k,h=keys.index(u),keys.index(v),keys.index(t)
            if rs[0][j]==rs[1][j] or rs[0][k]==rs[1][k]:return
            rhs^=rs[0][j]^rs[0][k]
            row^=1<<(i*6+ix[i][u]);row^=1<<(i*6+ix[i][v])
            modes.append(rs[0][h]^rs[1][h])
        keys=tuple(sorted(outs));target=R[A][keys];delta=tuple(modes[outs.index(t)] for t in keys)
        # If the three internal parity constraints are consistent, they give
        # two solutions related by complementing every internal endpoint.
        # Their target triples differ by precisely delta. At the fourth
        # rooted plane both must be lines, regardless of its endpoint flips.
        # Test whether its original relation contains any two such triples.
        if any(tuple(i^j for i,j in zip(a,delta)) in target for a in target):return
        return row,rhs,{'planes':list(vs),'directions':outs,'delta':delta}
    for i in range(n):
        for j in sorted(x for x in adj[i] if x>i):
            v=adj[i]&adj[j]
            for k in sorted(x for x in v if x>j):
                for l in sorted(x for x in v&adj[k] if x>k):
                    q=(i,j,k,l);d=[link[a,b] for a,b in combinations(q,2)]
                    if len(set(d))!=6:continue
                    for a in q:
                        t=condition((a,*(x for x in q if x!=a)))
                        if t:yield t

def run(n):
    bs,ls,third,block=load_tables(Path('../model'+n+'/model'))
    pivot={}; eq=[];cert=None; rank=0; bad=0;count=0
    for row,rhs,ctx in equations(bs,third):
        count+=1
        if cert is not None:continue
        eq.append((row,rhs,ctx));u=row;t=rhs;ids=1<<(len(eq)-1)
        while u:
            j=u.bit_length()-1
            if j not in pivot:pivot[j]=(u,t,ids);break
            a,b,v=pivot[j];u^=a;t^=b;ids^=v
        if not u and t:
            cert=[eq[j] for j in range(len(eq)) if (ids>>j)&1]
            assert sum(a.bit_count() for a,b,x in cert)%2==0
            z=r=0
            for a,b,_ in cert:z^=a;r^=b
            assert not z and r==1
            print(n,'incompatible all local endpoint assignments first at',count,'core',len(cert),flush=True)
    print(n,'equations',count,'rank before first contradiction',len(pivot),'conflict',cert is not None,flush=True)
    def conv(E):return [{'variables':[j for j in range(6*len(bs)) if row>>j&1], 'rhs':rhs,**ctx} for row,rhs,ctx in E]
    out={'model':n,'equations':count,'rank_before_first_contradiction':len(pivot),'inconsistent':cert is not None,'xor_certificate':conv(cert or [])}
    Path(n+'-flips.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
 for n in sys.argv[1:]:run(n)
