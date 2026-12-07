"""Replay every large-cofactor hit by factorization, exact width and an explicit divisor."""
import json
from pathlib import Path
sources=[('baby-10b-10000.tsv',17),('baby-100b-10000.tsv',13),('baby-1t-2000.tsv',None)]
rows=[]
for source, factor in sources:
    data=Path(source).read_text().splitlines()
    assert len(data)==(factor is not None)
    for line in data:
        F,C,last,L=map(int,line.split())
        f=F;p=2;blocks=[]
        while p*p<=f:
            e=0
            while f%p==0:
                f//=p;e+=1
            if e:blocks.append((p,e))
            p+=1 if p==2 else 2
        if f>1:blocks.append((f,1))
        assert int(''.join(str(z) for pair in blocks for z in pair))==C and last==blocks[-1][0]
        q,r=divmod(10*C*10**L+1,F-10)
        assert r==0 and 10**(L-1)<=q<10**L and last<q and factor<q and q%factor==0
        assert F*q==C*10**(L+1)+q*10+1
        rows.append(dict(F=F,C=C,blocks=blocks,terminal_digits=L,proper_factor=factor))
Path('large-prefix-composite-replay.json').write_text(json.dumps(rows,indent=2)+'\n')
print('checked',len(rows),'integer candidates across all three disjoint ranges')
