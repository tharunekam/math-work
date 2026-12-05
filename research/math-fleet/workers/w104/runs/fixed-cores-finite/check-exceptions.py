"""Check the two explicit small exceptional-specialization rows for d=13."""
from pathlib import Path
from math import gcd
from verify import check_mod,power
import sys
rows=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    n,d,low,b,*pts,trial=line.split()
    n,d,low=int(n),int(d),int(low)
    p=check_mod(n,low)
    assert d==13 and n not in rows
    b=int(b,16); pts=[int(x,16) for x in pts]
    assert len(set(pts))==len(pts)==6 and all(0<=v<2**n for v in pts)
    assert all(power(v,13,p)^power(v^1,13,p)==b for v in pts)
    rows.add(n)
assert rows=={n for n in range(12,22,4) if gcd(13,2**n-1)==1}
assert gcd(13,2**12-1)==13
print('Accepted all six distinct inputs at n=16 and n=20. At n=12 exponent 13 is not a unit.')
