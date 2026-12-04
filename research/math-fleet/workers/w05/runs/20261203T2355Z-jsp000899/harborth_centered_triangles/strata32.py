from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import argparse,json,sys
from geometry import H,SITES,FORMS,AREAS,E


def group_data():
    anchor_planes=set()
    neighbors={}
    for i,j in SITES:
        if j==3:continue
        p=(i,j);rows=defaultdict(list)
        for q in SITES:
            if p!=q:rows[H.squared(p,q)].append(q)
        assert Counter(map(len,rows.values()))=={1:17,2:5,4:1}
        quad=next(r for r in rows.values() if len(r)==4);assert all(k[1]==j for k in quad)
        if j==0:neighbors[i]=sorted(k[0] for k in quad)
        else:assert sorted(k[0] for k in quad)==neighbors[i]
        if p in ((0,0),(4,0)):
            anchor_planes.update(e for e in (H.normal(a,b) for a,b in combinations(rows,2)) if any(k!=H.Z for k in e[1:]))
    for i in range(8):
        reached={i}
        while True:
            larger=reached|{k for j in reached for k in neighbors[j]}
            if larger==reached:break
            reached=larger
        assert len(reached)==8
    freq=sorted([1]*17+[2]*5+[4],reverse=True)
    cap={n:sum(freq[:n//2-1]) for n in range(16,33,2)}
    assert cap[16]==15 and all(v<n-1 for n,v in cap.items() if n>16)
    return sorted(anchor_planes),neighbors,cap

def build(path):
    Aeq,adj,cap=group_data()
    ix={v:i for i,v in enumerate(FORMS)};it={v:i for i,v in enumerate(AREAS)}
    assert len(FORMS)==102 and len(FORMS)<=128
    print(len(FORMS),len(AREAS))
    for v in FORMS+AREAS:print(*H.flat((v,)))
    print(*(ix[H.squared(p,q)] for p,q in combinations(SITES,2)))
    print(*(it[H.proj(H.area(p,q,r))] for p,q,r in combinations(SITES,3)))
    I=tuple(tuple(H.ONE if i==j else H.Z for j in range(4)) for i in range(4));print(4,*H.flat(I))
    for e in E:print(3,*H.flat(H.rank1(e)))
    qpoints=set();seen=set();counts=Counter()
    for p,q in combinations(SITES,2):
        a,b=H.difference(p,q)
        if b==(H.Z,H.Z):continue
        qpoints.add(H.proj((H.norm2(b),H.neg(H.complex_dot(a,b)),H.area2(a,b),H.norm2(a))))
    dup=len(qpoints)
    for i,e in enumerate(Aeq):
        for f in E:
            if f==e:continue
            W=H.wedge(e,f);key=H.flat((W,))
            if key in seen:continue
            assert any(key);seen.add(key);typ,data=H.line(W);counts[typ]+=1
            if typ=='quadratic_extension':
                P,Q=data;assert H.dot(e,P)==H.dot(f,P)==H.dot(e,Q)==H.dot(f,Q)==H.Z
                print(2,*H.flat(data))
            elif typ in ('linear_K','quadratic_K'):
                for h in data:assert H.dot(e,h)==H.dot(f,h)==H.Z and H.sub(H.norm2(h[1:3]),H.mul(h[0],h[3]))==H.Z
                qpoints.update(data)
        if (i+1)%32==0:print(i+1,'/',len(Aeq),'anchor planes',file=sys.stderr,flush=True)
    for h in sorted(qpoints):print(1,*H.flat((h,)))
    report={'labels':len(SITES),'distance_forms':len(FORMS),'area_forms':len(AREAS),'four_neighbor_adjacency':adj,'anchor_capacity':cap,
        'rank_zero':1,'global_rank_one_planes':len(E),'anchor_planes_for_rank_two':len(Aeq),'rank_two_spaces':len(seen),'branch_counts':dict(counts),
        'distinct_K_rational_parameters':len(qpoints),'duplicate_parameters':dup,'total_strata':1+len(E)+counts['quadratic_extension']+len(qpoints)}
    path.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--summary',type=Path,required=True);a=p.parse_args();build(a.summary)
