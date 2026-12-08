"""Generate short Pocklington certificates for the large seeds in extended_rows.json."""
from pathlib import Path
from math import isqrt, gcd
from sympy import factorint
import json

work=Path(__file__).parent
rows=json.loads((work/'extended_rows.json').read_text())
certs={}
for d,chain in rows:
    q=chain[0]
    if q < 10**10: continue
    F=1
    powers=[]
    for p,e in sorted(factorint(q-1,limit=50000).items()):
        p,e=int(p),int(e)
        if p>10**10:break
        if not all(p%a for a in range(2,isqrt(p)+1)):continue
        base=next(a for a in range(2,200) if pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1)
        powers.append([p,e,base]);F*=p**e
        if F*F>q:break
    if F*F<=q:raise ArithmeticError(d)
    certs[str(q)]=powers
(work/'extended_prime_certificates.json').write_text(json.dumps(certs,indent=1)+'\n')
