"""Exact five-class minimization of sharp rectangle capacities at fixed density."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import json,runpy,sys
helper=runpy.run_path(str(Path(__file__).resolve().with_name('verify-c5-regular-edge-deletions.py')))
linear_solution=helper['linear_solution']
ordered_partitions=helper['ordered_partitions']
def exact(p):
    d=1-p
    bounds=[F(0),d,p,F(1)];edges=[(i,(i+1)%5) for i in range(5)]
    minimum=None;winners=set();spat=faces=solved=feasible=0
    for groups in ordered_partitions():
        k=len(groups)
        site=tuple(next(j for j,h in enumerate(groups) if v in h)for v in range(5))
        orbit={tuple(site[(i+h*s)%5]for h in range(5))for i in range(5)for s in (-1,1)}
        if site!=min(orbit):continue
        spat+=1
        for cat in combinations_with_replacement(range(7),k):
            if any(cat.count(c)>1 for c in [0,2,4,6]):continue
            fixed={j:bounds[val//2]for j,val in enumerate(cat) if not val%2}
            free=[j for j,val in enumerate(cat) if val%2];n=len(free)
            mult=[len(groups[j])for j in free]
            rhs=F(5,2)-sum(len(groups[j])*v for j,v in fixed.items())
            low=[bounds[cat[j]//2]for j in free];up=[bounds[cat[j]//2+1]for j in free]
            if not sum(a*b for a,b in zip(mult,low))<=rhs<=sum(a*b for a,b in zip(mult,up)):continue
            faces+=1;index={g:i for i,g in enumerate(free)}
            H=[[0]*n for _ in range(n)];C=[F(0)]*n
            for i,j in edges:
                a,b=sorted((site[i],site[j]))
                if cat[b]<=2:continue
                if cat[a]>=4:
                    for u in (a,b):
                        if u in index:C[index[u]]+=p
                else:
                    if a in index:C[index[a]]-=d
                    for l,r in [(a,b),(b,a)]:
                        if l in index:
                            row=index[l]
                            if r in index:H[row][index[r]]+=1
                            else:C[row]+=fixed[r]
            if free:
                rows=[[*H[i],-mult[i],-C[i]]for i in range(n)]+[[*mult,0,rhs]]
                sol=linear_solution(rows)
                if sol is None:continue
                solved+=1
                if any(x<l or x>h for x,l,h in zip(sol,low,up)):continue
                vals={**fixed,**dict(zip(free,sol[:-1]))}
            else:
                vals=fixed;solved+=1
            if any(vals[j]>vals[j+1]for j in range(k-1)):continue
            s=tuple(vals[g]for g in site)
            assert sum(s)==F(5,2)
            def rectangle(x,y):
                return max(F(0),x*(y-d),y*(x-d),p*(x+y-1))
            val=sum(rectangle(s[i],s[j])for i,j in edges)
            feasible+=1
            if minimum is None or val<minimum:minimum=val;winners={s}
            elif val==minimum:winners.add(s)
    return {'density':str(p),'ordered_partition_orbits':spat,'intersecting_face_systems':faces,
      'nonsingular_or_fixed_systems':solved,'feasible_stationary_with_multiplicity':feasible,
      'least_total_rectangle_mass':str(minimum),'target_p_over_two':str(p/2),
      'one_minimizer':list(map(str,min(winners)))}
if __name__=='__main__':
 p=F(sys.argv[1]) if len(sys.argv)>1 else F(5,8)
 report=exact(p)
 if p==F(5,8):
    assert report['least_total_rectangle_mass']=='5/16'
    assert report['ordered_partition_orbits']==61 and report['intersecting_face_systems']==2753
 print(json.dumps(report,indent=2))
