"""Verify fixed-degree factors by Frobenius fixed counts using a linear-map table."""
from pathlib import Path
import runpy

ROOT=Path(__file__).resolve().parent
V=runpy.run_path(str(ROOT/'verify-partial-roots.py'))

def squaring_operator(polynomial):
    degree=polynomial.bit_length()-1
    groups=[]
    power=1
    for _ in range((degree+7)//8):
        for _ in range(4):
            row=[0]
            for _ in range(2):
                row.extend(v^power for v in row[:])
                power=V['rem'](power<<2,polynomial)
            groups.append(row)
    def square_mod(x):
        out=0
        for j,a in enumerate(x.to_bytes((x.bit_length()+7)//8,'little')):
            base=4*j
            out ^= groups[base][a&3] ^ groups[base+1][(a>>2)&3]
            out ^= groups[base+2][(a>>4)&3] ^ groups[base+3][a>>6]
        return out
    return square_mod

# Retain only the current operator. A partial witness can share its preceding full witness.
current={}
def degree_counts(p,wanted):
    if p != current.get('polynomial'):
        current.clear()
        assert V['pgcd'](p,V['derivative'](p))==1
        current.update(polynomial=p,square=squaring_operator(p),counts={})
    cache=current['counts']
    checks=sorted({i for k in wanted for i in range(1,k+1) if k%i==0})
    missing=set(checks)-cache.keys()
    if missing:
        z=2
        for i in range(1,max(missing)+1):
            z=current['square'](z)
            if i in missing:
                cache[i]=V['pgcd'](p,z^2).bit_length()-1
    exact={}
    for i in checks:
        exact[i]=cache[i]-sum(v for d,v in exact.items() if i%d==0)
        assert exact[i]>=0 and exact[i]%i==0
    return {i:exact[i]//i for i in wanted}

if __name__ == '__main__':
    import gzip
    import json
    import sys

    checker = runpy.run_path(str(ROOT / 'verify-negative-cores.py'))
    checker['V']['degree_counts'] = degree_counts
    source = Path(sys.argv[1])
    opener = gzip.open if source.suffix == '.gz' else open
    with opener(source, 'rt') as stream:
        rows = json.load(stream)
    for row in rows:
        print(*checker['verify'](row), flush=True)
