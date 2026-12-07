from functools import cache
from pathlib import Path
from itertools import zip_longest
from subprocess import check_output

binary=Path(__file__).resolve().parent/'reflected'
total=0
for n in range(1,14):
    rows=[list(map(int,l.split())) for l in check_output([binary,str(n)],text=True).splitlines()]
    def permanent(R,C):
        @cache
        def rec(mask):
            if not mask:return 1
            i=R[len(R)-mask.bit_count()]
            return sum(abs(i-C[j])*rec(mask^(1<<j)) for j in range(len(C)) if mask&(1<<j))
        return rec((1<<len(C))-1)
    allsites=tuple(range(n)); assert rows[0]==[permanent(allsites,allsites)]
    cut=[tuple(i for i in allsites if i!=k) for k in allsites]
    for i in allsites:
        assert rows[i+1]==[permanent(cut[i],cut[j]) for j in allsites]
    total+=n*n
print('Subset enumeration matched all',total,'individual first minors and the 13 full permanents at orders 1 through 13.')
