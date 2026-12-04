"""Direct vertex rewrite of the existing forced-direction pressure identity."""
from pathlib import Path
from fractions import Fraction
from collections import deque
from datetime import datetime,timezone
import hashlib,json

ROOT=Path(__file__).resolve().parent


def check(path):
    raw=json.loads(path.read_text());n=raw.get('n')or raw['summary']['n'];N=1<<n
    E={tuple(sorted(e))for e in raw['edges']};d=[0]*N
    for a,b in E:d[a]+=1;d[b]+=1
    h=[2*x-n for x in d];g=[0]*N;k=[0]*N;penalty=0;rows=[]
    def kept(v,i):return tuple(sorted((v,v^(1<<i))))in E
    for i in range(n):
        sites=[v for v in range(N)if not(v>>i)&1];L={v:set()for v in sites}
        for v in sites:
            for j in range(n):
                if j!=i and kept(v,j)and kept(v^(1<<i),j):L[v].add(v^(1<<j))
        U={v for v in sites if v.bit_count()%2==0};V=set(sites)-U;mate={}
        def aug(u,seen):
            for v in sorted(L[u]-seen):
                seen.add(v)
                if v not in mate or aug(mate[v],seen):mate[u]=v;mate[v]=u;return True
            return False
        for u in sorted(U):aug(u,set())
        def reach(side):
            roots=side-set(mate);seen=set(roots);q=deque(roots)
            while q:
                u=q.popleft()
                nxt=L[u]-({mate[u]}if u in mate else set())if u in side else({mate[u]}if u in mate else set())
                for v in nxt-seen:seen.add(v);q.append(v)
            return seen
        A=reach(U);B=reach(V);assert not A&B
        X=(A&U)|(B&V);Y=(A&V)|(B&U);optional=set(sites)-X-Y
        assert set().union(*(L[v] for v in X))==Y if X else not Y
        S={v for v in sites if kept(v,i)};assert X<=S and not Y&S
        assert len(S)==len(sites)-len(mate)//2
        w={v:d[v]+d[v^(1<<i)]-2*int(v in S)+1 for v in sites}
        P_i=0;rem=set(optional)
        while rem:
            start=next(iter(rem));component={start};todo=[start];rem.remove(start)
            while todo:
                u=todo.pop()
                for v in L[u]&rem:rem.remove(v);component.add(v);todo.append(v)
            c0=component&U;c1=component&V;cs=component&S
            assert len(c0)==len(c1)==len(cs)
            w0,w1,ws=[sum(w[v]for v in part)for part in [c0,c1,cs]]
            assert ws<=min(w0,w1)
            P_i+=abs(w0-w1)+2*(min(w0,w1)-ws)
        for v in X|Y:
            sign=1 if v in X else -1
            for u in [v,v^(1<<i)]:g[u]+=sign;k[u]+=1
        penalty+=P_i
        rows.append({'axis':i,'forced_retained':len(X),'forced_missing':len(Y),'optional':len(optional),'penalty':P_i})
    av=lambda z:Fraction(sum(z),N)
    mh,mg,mk=av(h),av(g),av(k);assert mh==mg
    vh=av([(v-mh)**2 for v in h]);vg=av([(v-mg)**2 for v in g]);cov=av([(a-mh)*(b-mg)for a,b in zip(h,g)])
    assert av([a*(a-b)for a,b in zip(h,g)])+Fraction(2*penalty,N)==n-mk
    assert vh==n-mk-Fraction(2*penalty,N)+cov
    return {'source':path.name,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'n':n,'edges':len(E),
            'mean_h':str(mh),'mean_g':str(mg),'mean_k':str(mk),'variance_h':str(vh),'variance_g':str(vg),
            'covariance_h_g':str(cov),'total_optional_penalty':penalty,'directions':rows}


if __name__=='__main__':
    paths=[ROOT/'q4-joint-normal-positive-Q0.json',ROOT/'joint-flow-milp-q5-positive-Q0.json',
           ROOT/'direction-normalized-124.json',ROOT/'direction-normalized-126.json',
           ROOT.parent/'overlap'/'q8-683'/'reference-q8-682.json']
    out={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
         'scope':'Exact rational vertex covariance rewrite of the existing forced-direction pressure decomposition.',
         'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'graphs':[check(p)for p in paths]}
    (ROOT/'forced-vertex-covariance-checks.json').write_text(json.dumps(out,indent=2)+'\n')
    for r in out['graphs']:print(r['source'],'Var h',r['variance_h'],'Var g',r['variance_g'],'Cov',r['covariance_h_g'],'E k',r['mean_k'],'P',r['total_optional_penalty'])
