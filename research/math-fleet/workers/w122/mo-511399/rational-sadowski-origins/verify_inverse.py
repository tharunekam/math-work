"""Check the proposed rational-root lists independently using elementary certificates."""
from fractions import Fraction as Q
from math import gcd,isqrt,lcm
from pathlib import Path
from itertools import permutations
import json,sys
from inverse import solv
from rational import previous
p=Path(__file__).resolve().parent
def primes():
    p=2
    while True:
        if all(p%d for d in range(2,isqrt(p)+1)):yield p
        p+=1
def trim(cs):
    while cs and not cs[0]:cs.pop(0)
    return cs
def check(q):
    n,d=q.numerator,q.denominator
    co=[Q(k) for k in (-144*n,12*d-312*n,7*d-217*n,d-49*n)]
    roots=sorted(solv(q))
    for r in roots:
        count=0
        while len(co)>1:
            v=[]
            for c in co:v.append(c+(r*v[-1] if v else 0))
            if v[-1]:break
            co=v[:-1];count+=1
        assert count
    den=lcm(*(x.denominator for x in co));cs=[int(x*den) for x in co];g=gcd(*cs);cs=[v//g for v in cs]
    if len(cs)==4:
        for pr in primes():
            if cs[0]%pr and all((((cs[0]*i+cs[1])*i+cs[2])*i+cs[3])%pr for i in range(pr)):break
        cert=['no_root_mod_prime',pr]
    elif len(cs)==3:
        A,B,C=cs;D=B*B-4*A*C
        assert D<0 or isqrt(D)**2!=D
        cert=['nonsquare_discriminant',str(D)]
    else:
        assert len(cs)==1
        cert=['all_linear_factors_removed']
    return [str(q),[str(r) for r in roots],cert]
def run():
    qs=sorted({(b-a)/(c-a) for l in previous() for a,b,c in permutations((Q(0),l,Q(1)))})
    rows=[check(q) for q in qs]
    counts={}
    for _,_,c in rows:counts[c[0]]=counts.get(c[0],0)+1
    out={'source_shapes':len(previous()),'polynomials':len(qs),'certificate_counts':counts,'largest_prime':max(v[2][1] for v in rows if v[2][0]=='no_root_mod_prime'),'rows':rows}
    (p/'inverse-root-certificates.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items() if k!='rows'},flush=True)
if __name__=='__main__':run()
