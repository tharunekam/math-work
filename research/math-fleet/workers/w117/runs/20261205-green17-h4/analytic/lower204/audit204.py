"""Check every listed 102-cell coloring and rule out a disjoint pair using integer sets of possible right halves."""
from hashlib import sha256
import json
from pathlib import Path
from itertools import combinations
def cross_rows(n, split):
    for d in range(1,(n-1)//16+1):
        for a in range(n-16*d):
            row=tuple(range(a,a+17*d,d))
            if split is None or a<split<=row[-1]: yield row
def mask(points):
    return sum(1<<x for x in points)
pats=sorted(tuple(map(int,l.split())) for l in Path('exact102-halfjoin.txt').read_text().splitlines())
assert len(pats)==len(set(pats))==3208
rows=[mask(row) for row in cross_rows(102,None)]
for p in pats:
    assert len(set(p))==len(p)==8 and 0<=min(p) and max(p)<102
    for a,b in combinations(p,2): assert 2*b-a not in p
    m=mask(p);assert all(m&row for row in rows)
canonical=''.join(' '.join(map(str,p))+'\n' for p in pats)
Path('exact102-eight.sorted.txt').write_text(canonical)
pms=list(map(mask,pats))
cross=[(mask(x for x in row if x<102),mask(x-102 for x in row if x>=102)) for row in cross_rows(204,102)]
assert len(cross)==648
right=[sum(1<<i for i,p in enumerate(pms) if p&r) for _,r in cross]
bluecount=redpass=0;all_right=(1<<len(pats))-1;visited=0;ok=[]
for ix,(p,pm) in enumerate(zip(pats,pms)):
    candidates=all_right
    for (l,_),rs in zip(cross,right):
        if not (l&pm): candidates &= rs;visited+=1
        if not candidates: break
    bluecount+=candidates.bit_count()
    while candidates:
        kind=candidates&-candidates;j=kind.bit_length()-1;candidates-=kind
        xs=(*p,*(q+102 for q in pats[j]));s=set(xs)
        ok.append((ix,j)) if not any(2*b-a in s for a,b in combinations(xs,2)) else None
assert not ok
report={'domain':204,'red_budget':16,'exact_102_with_8_red':len(pats),'split51_counts':{'3+5':330,'4+4':2548,'5+3':330},'exact_102_text_sha256':sha256(canonical.encode()).hexdigest(),'exact_102_text_bytes':len(canonical),'all_pairs':len(pats)**2,'no_crossing_red3_cpp':1730416,'crossing_blue17_constraints':len(cross),'crossing_blue17_passing':bluecount,'joint_passing':len(ok),'left_rows_before_empty':visited}
Path('native-204.json').write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)
