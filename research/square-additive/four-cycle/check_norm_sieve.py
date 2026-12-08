"""Independent controls for finite reduction, bad-denominator limits and divisor filtering."""
import argparse,hashlib,json,subprocess
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,prod
from pathlib import Path
from sympy import primerange
from cycle_ratios import factor
from nine_prime_norm import EDGES,bit
from relation_orbits import orbits
from norm_search import residue_data,residues

def go(engine,fixture):
    controls=json.loads(fixture.read_bytes())['nine_prime_controls']
    checked=0;at_infinity=0
    for control in controls:
        cols=control['columns'];q=control['root_denominator'];nums=control['root_numerators']
        pos,neg=control['relation']
        k=[pos.count(i)-neg.count(i) for i in range(10)]
        r=F(control['ratio'])
        for p in map(int,primerange(3,150)):
            if len({c%p for c in cols})!=5:continue
            pts,inf=residue_data(cols,p)
            value=r.numerator*pow(r.denominator,-1,p)%p
            assert value in residues(k,p,pts,inf)
            if q%p==0:
                # Derive the sign directly from the actual root numerators,
                # independently of the manufactured fixture's sign labels.
                a=nums[0]%p
                sig=[1 if (x-a)%p==0 else -1 for x in nums]
                assert all((x-s*a)%p==0 for s,x in zip(sig,nums))
                pat=sum((sig[i]<0)<<(i-1) for i in range(1,5))
                value2=1
                for j,e in enumerate(k):
                    i,l=EDGES[j]
                    if sig[i]==sig[l]:term=2*sig[i]
                    else:term=(cols[i]-cols[l])*pow(2*sig[i],-1,p)
                    value2=value2*pow(term%p,e,p)%p
                assert value==value2
                at_infinity+=1
            checked+=1
    # Testing every divisor on a small input independently of the native
    # Cartesian-product and bitset algorithm.
    factors=[(2,4),(3,2),(5,3),(7,1),(11,2),(13,1)]
    ds={1}
    for p,e in factors:ds={d*p**j for d in ds for j in range(e+1)}
    gs=[17,19,23,29,31,37,41]
    selected={d for d in ds if d%11 in (1,3,5)}
    gates=[]
    for j,p in enumerate(gs):
        bits=[0]*p
        for d in sorted(selected)[:3+j]:bits[d%p]=1
        gates.append(bits)
    raw=f"{len(factors)} {len(gs)}\n"+''.join(f"{p} {e}\n" for p,e in factors)+''.join(f"{p} {''.join(map(str,b))}\n" for p,b in zip(gs,gates))
    cp=subprocess.run([str(engine.resolve())],input=raw,text=True,capture_output=True,check=True)
    got={int(x) for x in cp.stdout.split()}
    want={d for d in ds if all(b[d%p] for b,p in zip(gates,gs))}
    assert got==want and want
    return {"actual_rational_reductions":checked,"actual_p_divides_denominator_controls":at_infinity,"native_brute_divisors":len(ds),"native_brute_survivors":len(got),"native_exit":cp.returncode}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--engine',required=True,type=Path);p.add_argument('--fixture',required=True,type=Path);p.add_argument('--out',required=True,type=Path)
    a=p.parse_args();v=go(a.engine,a.fixture);a.out.write_text(json.dumps(v,indent=2)+"\n");print(v)
