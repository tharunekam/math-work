from functools import cache
from pathlib import Path
from sympy import primerange
from inert_indices import images
from math import prod
memo=cache(images)
for file in ('systems3.tsv','systems4.tsv'):
    out=[]
    for line in Path(file).read_text().splitlines():
        v=tuple(map(int,line.split()));w=0
        for q in primerange(5,107):
            if q%3!=2 or prod(v)%q==0:continue
            if memo(v[:3],q).isdisjoint(memo(v[3:],q)):
                w=q;break
        out.append(w)
    Path(file.replace('.tsv','_local.tsv')).write_text(''.join(str(q)+'\n' for q in out))
    print(file,len(out),'systems with unbounded residue-class lift',sum(bool(q) for q in out),'max prime',max(out))
