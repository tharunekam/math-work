"""Check archived factor, primality and exact H4 evidence with Python alone."""
from itertools import product
from math import gcd, prod
from pathlib import Path
from sys import argv
import json

def replay(path):
    data=json.loads(Path(path).read_text())
    K=int(data['header']['K'])
    cutoff=int(data['header']['max_q'])
    certificates={int(p):v for p,v in data['prime_certificates'].items()}
    proved=set()
    for p,c in sorted(certificates.items()):
        if p==2:
            assert not c
        else:
            factors={int(q):e for q,e in c['factors'].items()}
            assert factors and all(q in proved and e>=1 for q,e in factors.items())
            assert prod(q**e for q,e in factors.items())==p-1
            for q in factors:
                a=c['witnesses'][str(q)]
                assert 1<a<p and pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
        proved.add(p)
    for row in data['records']:
        n=int(row['n']); f={int(q):e for q,e in row['factors'].items()}
        assert 10**(K-1)<=n<10**K-2 and set(f)<=proved
        assert all(e>=1 for e in f.values()) and prod(q**e for q,e in f.items())==n
        ds=sorted(x for t in product(*(tuple(q**j for j in range(e+1)) for q,e in f.items()))
                  if (x:=prod(t))<10**9)
        terms={q:prod(map(int,str(n//q))) for q in ds}
        assert len(terms)==row['cofactors']
        assert sum(v>0 for v in terms.values())==row['positive_terms']
        assert sum(v for q,v in terms.items() if q<=cutoff)==int(row['partial'])
        assert sum(terms.values())==int(row['total'])
        assert 3757*9**K-3000*sum(terms.values())==int(row['integer_margin'])>=0
        assert all(terms[q]==v for q,v in row['top'])
    print(path, len(proved), 'recursive primality certificates;',len(data['records']),'exact small-cofactor sums')
for f in argv[1:]:replay(f)
