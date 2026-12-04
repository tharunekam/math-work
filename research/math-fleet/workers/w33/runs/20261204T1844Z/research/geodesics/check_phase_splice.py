"""Direct Q3 phase-splice enumeration and global-extremizer cut checks."""
from pathlib import Path
from itertools import combinations
from datetime import datetime,timezone
import hashlib,json,time
ROOT=Path(__file__).resolve().parent


def run():
    start=time.monotonic();n=3;N=8
    E=[(v,v^(1<<i))for v in range(N)for i in range(n)if not(v>>i)&1];idx={e:k for k,e in enumerate(E)}
    faces=[]
    for i,j in combinations(range(n),2):
        for v in range(N):
            if v&((1<<i)|(1<<j)):continue
            a,b,c,d=v,v^(1<<i),v^(1<<j),v^(1<<i)^(1<<j)
            faces.append(sum(1<<idx[tuple(sorted(e))]for e in[(a,b),(a,c),(b,d),(c,d)]))
    free=lambda m:all((m&f)!=f for f in faces)
    graphs=[m for m in range(4096)if free(m)];maxm=max(m.bit_count()for m in graphs)
    phase_cases=0;cross_choices=0;global_cases=0
    for mask in graphs:
        for i in range(3):
            a=lambda z:(z&((1<<i)-1))|((z>>i)<<(i+1))
            F=[]
            base_edges=[(0,1),(0,2),(1,3),(2,3)]
            for p in range(2):
                F.append({(u,v)for u,v in base_edges if(mask>>idx[tuple(sorted((a(u)|(p<<i),a(v)|(p<<i))))])&1})
            L=F[0]&F[1];J=F[0]|F[1]
            retained=sum((mask>>idx[a(z),a(z)|(1<<i)])&1 for z in range(4));t=retained-2
            r=[sum(x in e for e in F[0])-sum(x in e for e in F[1])for x in range(4)]
            for phase in range(16):
                side=lambda x:(phase>>x)&1
                K0={e for e in F[0]if side(e[0])and side(e[1])}|{e for e in F[1]if not side(e[0])and not side(e[1])}
                cross=[e for e in L if side(e[0])!=side(e[1])]
                cut=sum(side(x)!=side(y)for x,y in J)
                best=-1
                for select in range(1<<len(cross)):
                    choose={e for j,e in enumerate(cross)if(select>>j)&1};K=K0|choose
                    full=len(K)==4
                    # The only possible full face has exactly two common
                    # crossing edges parallel, both selected, with both
                    # fixed internal sides selected.
                    bad=(len(cross)==2 and (cross[0][0]^cross[0][1])==(cross[1][0]^cross[1][1])
                         and len(K0)==2 and len(choose)==2)
                    assert full==bad
                    cross_choices+=1
                    if not full:best=max(best,len(choose))
                assert 2*best>=len(cross)
                phase_cases+=1
                if mask.bit_count()==maxm:
                    signed=sum(r[x]*(1 if side(x)else -1)for x in range(4))
                    assert abs(signed)<=2*(t+cut)
                    assert 2*t>=signed-2*cut+2*(2*best-len(cross))
                    global_cases+=1
    return {'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
            'scope':'All square-free Q3 graphs, facet axes, vertex phases and common-crossing selections; cut bounds for all edge-maximizing Q3 graphs.',
            'graphs':len(graphs),'phase_cases':phase_cases,'common_crossing_selections':cross_choices,
            'global_maximum_phase_cases':global_cases,'seconds':time.monotonic()-start,
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    out=run();(ROOT/'phase-splice-checks.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
