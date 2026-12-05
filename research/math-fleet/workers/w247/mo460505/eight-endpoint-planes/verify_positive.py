from pathlib import Path
from itertools import combinations,product
from collections import Counter
import json,hashlib
from glue import complete
def run(s,template,bs):
    point=lambda d:2*abs(d)-1+(d<0)
    planes=[tuple(point(d) for d in row) for row in s];projs=[{abs(d):point(d) for d in row} for row in s]
    assert len(planes)==8 and all(len(set(row))==13 for row in planes)
    sectionLines=[{tuple(sorted(row[i] for i in t)) for t in template} for row in planes]
    vertical={(0,2*d-1,2*d) for d in range(1,67)}
    rootLines=[];rootPlanes=[]
    def pairs(row):return set(combinations(sorted(row),2))
    pr=set()
    for b in bs:
        assert len(set(b))==6 and not pairs(b)&pr;pr|=pairs(b)
        local=set();phys=(0,)+tuple(q for d in b for q in (2*d-1,2*d));rootPlanes.append(phys)
        for S,L in zip(projs,sectionLines):
            cut=tuple(sorted(set(b)&S.keys()))
            assert len(cut) in (0,1,3)
            if len(cut)==3:
                actual=tuple(sorted(S[d] for d in cut));assert actual in L
                local.add(tuple(sorted(2*b.index(d)+(S[d]%2==0) for d in cut)))
        assigned=complete(tuple(sorted(local)));assert assigned is not None
        rootLines.append({tuple(sorted(phys[x+1] for x in r)) for r in assigned}|{(0,2*d-1,2*d) for d in b})
    union=sorted(set.union(vertical,*sectionLines,*rootLines));th={}
    for r in union:
        assert len(set(r))==3
        for a,b in pairs(r):
            assert (a,b) not in th
            c,=set(r)-{a,b};th[a,b]=c
    hulls=0;para=0
    for P in planes+rootPlanes:
        S=set(P);L={r for r in union if set(r)<=S};assert len(L)==26
        for a,b in pairs(P):assert th[a,b] in S
        for r in combinations(sorted(P),3):
            if r in L:continue
            vs=set(r)
            while True:
                w=vs|{th[a,b] for a,b in pairs(vs)}
                if w==vs:break
                vs=w
            assert vs==S;hulls+=1
        for r in L:
            for x in S-set(r):assert sum(x in l and not(set(r)&set(l)) for l in L)==3;para+=1
    signature=[]
    for assignment in product(range(2),repeat=3):
        triple=tuple(2*d-1+t for d,t in zip((1,2,3),assignment));supports=[i for i,P in enumerate(planes) if set(triple)<=set(P)];assert len(supports)==1 and triple not in union
        signature.append({'bits':assignment,'points':triple,'external_plane_index':supports[0]})
    assert all(not{1,2,3}<=set(b) for b in bs)
    report={'ambient_points':133,'rooted_planes':len(bs),'external_planes':8,'closed_planes':len(rootPlanes)+8,'ambient_lines':len(union),'covered_pairs':len(th),'missing_pairs':8778-len(th),'triangle_hulls_verified':hulls,'line_point_parallel_counts_verified':para,'endpoint_assignments':signature,'intersection_sizes_of_external_planes':dict(Counter(len(set(a)&set(b)) for a,b in combinations(planes,2)))}
    return union,report
if __name__=='__main__':
    s=json.loads(Path('sections.json').read_text());t=json.loads(Path('template.json').read_text())
    bs=[tuple(map(int,row.split())) for row in Path('root-directions.txt').read_text().splitlines()]
    lines,r=run(s,t,bs);Path('ambient-lines.txt').write_text(''.join(' '.join(map(str,v))+'\n' for v in lines));Path('receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(r)
