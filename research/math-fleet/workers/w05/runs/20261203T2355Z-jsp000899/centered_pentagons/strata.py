"""All necessary distance-equality strata after choosing a noncentral anchor."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys
from geometry import AREAS,ANCHOR,E,F,FORMS,K,SITES,duplicates


def main(out,summary):
    ix={v:i for i,v in enumerate(FORMS)};it={v:i for i,v in enumerate(AREAS)}
    print(len(FORMS),len(AREAS),file=out)
    for v in FORMS+AREAS:print(*K.flats((v,)),file=out)
    print(*(ix[K.squared(p,q)] for p,q in combinations(SITES,2)),file=out)
    print(*(it[K.projective(K.area(p,q,r))] for p,q,r in combinations(SITES,3)),file=out)
    # Rank zero cannot supply even 15 neighbors in seven colors: verify the
    # exact top-s capacity for each even target, including all larger targets.
    anchor_counts=sorted(ANCHOR.values(),reverse=True)
    caps={n:sum(anchor_counts[:n//2-1]) for n in range(16,37,2)}
    assert all(cap<n-1 for n,cap in caps.items())
    qpoints=duplicates();n_duplicate=len(qpoints);seen=set();counts=Counter()
    for i,e in enumerate(E):
        print(3,*K.flats(K.rank1(e)),file=out)
        for f in F:
            if f==e:continue
            W=K.wedge(e,f);key=K.flats((W,))
            if key in seen:continue
            assert any(key);seen.add(key)
            case,data=K.line(W);counts[case]+=1
            if case=='quadratic_extension':
                P,Q=data;assert K.dot(e,P)==K.dot(e,Q)==K.dot(f,P)==K.dot(f,Q)==K.Z
                print(2,*K.flats(data),file=out)
            elif case in ('linear_K','quadratic_K'):
                for h in data:
                    assert K.dot(e,h)==K.dot(f,h)==K.Z and K.sub(K.znorm(h[1:3]),K.mul(h[0],h[3]))==K.Z
                qpoints.update(data)
        if (i+1)%32==0:print(i+1,'of',len(E),'anchor planes',file=sys.stderr,flush=True)
    for p in sorted(qpoints):print(1,*K.flats((p,)),file=out)
    result={'labels':len(SITES),'formal_distances':len(FORMS),'area_profiles':len(AREAS),
        'anchor_capacity_by_even_target':caps,'rank_0_eliminated_by_anchor':True,'anchor_planes':len(E),'global_planes':len(F),
        'distinct_rank_two_spaces':len(seen),'case_counts':dict(counts),'duplicate_parameters':n_duplicate,
        'distinct_K_rational_parameters':len(qpoints),'total_strata':len(E)+counts['quadratic_extension']+len(qpoints)}
    summary.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--summary',type=Path,required=True);a=p.parse_args();main(sys.stdout,a.summary)
