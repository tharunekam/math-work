"""Check every obstruction using Python integers and exact rational inclusion-exclusion."""
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path


def verify(data):
    base = 970157363036161
    if data['base'] != base or data['exceptional_primes'] != [53,base]:
        raise ValueError('Wrong secondary prime or exceptions')
    certs=data['lucas']; rows=data['rows']; visited=set(); parts=defaultdict(list)
    @cache
    def prime(p):
        if p<30000:
            return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
        node=certs[str(p)];g=node['g'];pairs=node['factors']
        return (1<g<p and len({s for s,_ in pairs})==len(pairs) and
                all(1<s<p and a>=1 and prime(s) for s,a in pairs) and
                prod(s**a for s,a in pairs)==p-1 and pow(g,p-1,p)==1 and
                all(gcd(pow(g,(p-1)//s,p)-1,p)==1 for s,_ in pairs))
    for row in rows:
        k,d,seed,paths,r=(row[x] for x in ('k','d','seed','paths','terminal'))
        if (k,d) in visited or k<0 or d<1 or d%2==0:raise ValueError('Invalid or repeated level')
        visited.add((k,d)); parts[k].append(d)
        vals={p for path in paths for p in path}|{r}
        if not all(prime(p) and p not in (2,53,base) for p in vals):raise ValueError('Uncertified ordinary prime')
        if pow(base,d*(2**k),seed)!=seed-1:raise ValueError('Invalid modular witness')
        if any(not path or path[0]!=seed for path in paths):raise ValueError('Wrong starting prime')
        for path in paths:
            if not all((p+1)%s==0 for p,s in zip(path,path[1:])):raise ValueError('Broken successor chain')
        ends=[path[-1] for path in paths]
        if not (len(ends)==1 and (ends[0]+1)%r**2==0 or
                len(ends)==2 and ends[0]!=ends[1] and all((p+1)%r==0 for p in ends)):
            raise ValueError('No forced square')
    out={}
    for k,ds in sorted(parts.items()):
        if any(a!=b and a%b==0 for a in ds for b in ds):raise ValueError('A proper divisor covers this row')
        coeff=Counter({1:1})
        for d in ds:
            for m,v in list(coeff.items()):coeff[lcm(m,d)]-=v
        allowed=sum((Fraction(v,m) for m,v in coeff.items()),Fraction(0))
        assert 0 <= allowed < 1 and (allowed == 0) == (1 in ds)
        out[k]={'forbidden_divisors':sorted(ds),'surviving_fraction_of_odd_t':str(allowed)}
    return {'rows':len(rows),'levels':out}


if __name__=='__main__':
    print(json.dumps(verify(json.loads(Path(__file__).with_name('certificate.json').read_bytes())),indent=2))
