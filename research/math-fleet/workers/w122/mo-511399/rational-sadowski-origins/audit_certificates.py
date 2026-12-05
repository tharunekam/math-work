"""Verify all cubic roots and all rational Sadowski Pell parameters with stdlib only."""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt,gcd,lcm
from pathlib import Path
import gzip,json
p=Path(__file__).resolve().parent
shapes=list(map(Q,json.loads((p/'reference-shapes.json').read_text())))
shape_for={(b-a)/(c-a):l for l in shapes for a,b,c in permutations((Q(0),l,Q(1)))}
qs=set(shape_for)
doc=json.loads(gzip.decompress((p/'inverse-root-certificates.json.gz').read_bytes()))
rows=doc['rows'];assert len(rows)==len(qs) and {Q(q) for q,_,_ in rows}==qs
actual=set()
for st,rs,cert in rows:
    q=Q(st);n,d=q.numerator,q.denominator
    C=list(map(Q,[-144*n,12*d-312*n,7*d-217*n,d-49*n]))
    for rt in rs:
        t=Q(rt);mult=0
        while len(C)>1:
            a=C[0];quo=[a]
            for x in C[1:]:
                a=a*t+x;quo.append(a)
            if a:break
            C=quo[:-1];mult+=1
        assert mult
        f=33*t*t+46*t+17
        if f>=0:
            s=Q(isqrt(f.numerator),isqrt(f.denominator))
            B=12*t+7;c=12*t*t+19*t+8;A=B*c
            if s*s==f and A and len({-B,-c,-A})==3:actual.add((shape_for[q],t,s))
    L=lcm(*(x.denominator for x in C));C=[int(x*L) for x in C];g=gcd(*C);C=[x//g for x in C]
    if cert[0]=='no_root_mod_prime':
        pr=cert[1];assert pr>=2 and all(pr%z for z in range(2,isqrt(pr)+1))
        a,b,c,d=C;assert a%pr and all((((a*z+b)*z+c)*z+d)%pr for z in range(pr))
    elif cert[0]=='nonsquare_discriminant':
        a,b,c=C;D=b*b-4*a*c;assert int(cert[1])==D and (D<0 or isqrt(D)**2!=D)
    else:assert cert==['all_linear_factors_removed'] and len(C)==1
expected={(Q(l),Q(t),Q(s)) for l,t,s in json.loads((p/'inverse-all.json').read_text())['parameters']}
assert actual==expected
print('Verified',len(shapes),'geometric shapes,',len(rows),'full rational root certificates,',len(actual),'nonsingular Pell parameters.')
