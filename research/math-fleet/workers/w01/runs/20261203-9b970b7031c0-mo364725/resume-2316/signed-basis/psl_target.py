"""Search full PSL orbit unions necessarily containing a high ridge."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb,lcm
import json
import sys


def screen(j):
    m=j['q']+1; cs=j['columns']; rs=j['rows']; cap=comb(m-1,4)
    den=lcm(*range(5,m+1))
    vweight=[[n*t*(den//(4+t)) for t in range(m-3)] for n in rs]
    # Invariant degree-3-cycle components can be removed together at ≥ half rate.
    # A candidate residue therefore meets this strict necessary maximum-degree bound.
    high=(17*(m-4))//(m-60)+1
    if high>m-4: return {'q':j['q'],'no_candidates_by_bound':True}
    weights=[c['facets'] for c in cs]
    inci=[[(int(r),t) for r,t in c['degrees'].items()] for c in cs]
    hubinfo=[]; caught=set(); valid=0; candidates=[]
    for r,size in enumerate(rs):
        labels=[i for i,c in enumerate(cs) if str(r) in c['degrees']]
        green=[i for i in range(len(cs)) if i not in labels]
        green.sort(key=lambda i:weights[i])
        @lru_cache(None)
        def mh(i,space):
            if i==len(labels): return 0
            f=weights[labels[i]]
            return max(mh(i+1,space), cs[labels[i]]['degrees'][str(r)]+mh(i+1,space-f) if f<=space else 0)
        maxdeg=mh(0,cap)
        if maxdeg<high:
            hubinfo.append((r,maxdeg,0)); continue
        nhubs=0
        def refine(choice,left):
            nonlocal valid
            key=tuple(sorted(choice))
            if key in caught: return
            caught.add(key)
            deg=[0]*len(rs)
            for i in key:
                for ri,t in inci[i]: deg[ri]+=t
            if any(x in (1,2) for x in deg): return
            f=cap-left; h=sum(n for n,d in zip(rs,deg) if d)
            if m*f>(m-4)*h or 2*sum(n for n,d in zip(rs,deg) if d==3)>f: return
            valid+=1
            le=sum(vweight[t][d] for t,d in enumerate(deg))
            if 2*le<den*f:
                candidates.append({'labels':key,'f':f,'h':h,'degree':deg,'lex':str(Fraction(le,den*f))})
        def extend(start,choice,space):
            refine(choice,space)
            for k in range(start,len(green)):
                pos=green[k];w=weights[pos]
                if w>space: break
                extend(k+1,choice+[pos],space-w)
        def enumerate_hubs(pos,choice,space,degree):
            nonlocal nhubs
            if degree+mh(pos,space)<high: return
            if pos==len(labels):
                nhubs+=1
                extend(0,choice,space);return
            enumerate_hubs(pos+1,choice,space,degree)
            i=labels[pos]; w=weights[i]
            if w<=space:
                enumerate_hubs(pos+1,choice+[i],space-w,degree+cs[i]['degrees'][str(r)])
        enumerate_hubs(0,[],cap,0)
        hubinfo.append((r,maxdeg,nhubs))
    return {'q':j['q'],'min_high_degree':high,'maximums_and_pattern_counts':hubinfo,
            'orbit_unions_screened':len(caught),'pass_forest_support_constraints':valid,
            'candidate_count':len(candidates),'candidates':candidates[:10]}


if __name__=='__main__':print(json.dumps(screen(json.load(open(sys.argv[1]))),indent=2))
