import json
from math import isqrt
from pathlib import Path
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
rows=[]
for p in range(5,258):
    if not prime(p):
        continue
    m=p-1
    graph_checks=[]
    for g in range(2,p):
        y=1
        positions=[]
        for k in range(m):
            positions.append(k+m*((k-y)%p))
            y=y*g%p
            if y==1:
                break
        if len(positions)!=m:
            continue
        positions.sort()
        gaps=[b-a-1 for a,b in zip(positions,positions[1:]+[positions[0]+p*m])]
        assert len(set(x%p for x in positions))==m
        assert len(set(x%m for x in positions))==m
        assert max(gaps)>=2*p+(p>=7)
        if p<=31:
            diffs={(a-b)%(p*m) for a in positions for b in positions if a!=b}
            assert len(diffs)==m*(m-1)
            s0=s1=sc=su2=suc=sc2=sq=0
            x=pow(g,-1,p)
            a=pow(x-1,-1,p)
            d=1-pow(x,3,p)
            vals=[pow(g,j,p) for j in range(2*m)]
            for u in range(p):
                for c in range(p):
                    v=1
                    for j,slope in enumerate(vals):
                        v=v*(u+j-c*slope)%p
                        if v==0:break
                    s0+=v
                    s1+=u*v
                    sc+=c*v
                    su2+=u*u*v
                    suc+=u*c*v
                    sc2+=c*c*v
                    sq+=v*(x*c-u+1)*(d*((1+x+x*x)*c-u+2)-x*(1+x))
            expected=(-2,-3,-2*a,-5,-(4*x-2)*a*a,-2*a*a,-x*(x*x+1)*a)
            actual=(s0,s1,sc,su2,suc,sc2,sq)
            assert all((v-z)%p==0 for v,z in zip(actual,expected)), (p,g,[v%p for v in actual],[v%p for v in expected])
        graph_checks.append(max(gaps))
    rows.append({'prime':p,'primitive_graphs':len(graph_checks),'minimum_longest_empty':min(graph_checks),'guarantee':2*p+(p>=7),'moments_checked':p<=31})
out={'prime_count':len(rows),'graph_count':sum(r['primitive_graphs'] for r in rows),'moment_graph_count':sum(r['primitive_graphs'] for r in rows if r['moments_checked']),'rows':rows}
Path(__file__).with_name('replay.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='rows'})
