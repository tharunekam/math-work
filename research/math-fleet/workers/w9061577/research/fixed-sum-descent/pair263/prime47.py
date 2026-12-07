"""Independent exhaustive F47 proof. No logarithm table or generic network needed."""
from pathlib import Path
import json

folder=Path(__file__).resolve().parent
worker=folder.parent.parent.parent
for h,coeff,L,indices,alpha in [
    (4,[38,3,21,21,23],9,[25,30,41],44),
    (9,[8,14,45,32,24],39,[27,23,46],43)]:
    file=worker/f'verification/plus263-hensel/p{h}/p{h}.log'
    records=(json.loads(line) for line in file.read_text().splitlines() if line.startswith('["prime",'))
    _,p,table=next(row for row in records if row[1]==47)
    roots={r:(u,v,a) for r,u,v,a in table}
    rows=[roots[i] for i in indices]
    assert [row[:2] for row in rows]==[(27,42),(34,37),(24,37)]
    assert [(rows[0][i]**3*rows[1][i]-target*rows[2][i]**6)%47
            for i,target in enumerate([1,1,alpha])]==[0,0,0]
    assert [pow(5,i,47) for i in [14,24,34,42,23,2]]==[27,42,34,37,46,25]
    assert (14*19-11)%23==2
    points=0
    for s in range(p):
        for t in range(p):
            form=sum(c*s**(4-i)*t**i for i,c in enumerate(coeff))%p
            if form!=1: continue
            points+=1
            a,b,c=[(L*s-r*t)%p for r in indices]
            assert a*b*c%p and (a**6*b*b-alpha**2*c**12)%p
    assert points==36
    print(f'h={h}, 36 plane points, all violate single F47 character; two unit rows independent mod 23')
