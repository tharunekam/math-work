"""Classify both orientations of the p-order tail test for small unique supplier q at joint maximum 56598313."""
import hashlib
import json
from collections import Counter
from pathlib import Path
from prime_grid import differences,prefixes
from mixed_seven_grid import circular_key


def phase_shapes(p,q,g,a,ell,width):
    m=q*q
    D=p*m
    M=10**width
    t=[(p*a*pow(g,j,m)+ell*j*m)%D for j in range(p)]
    entries=[divmod(M*r,D) for r in t]
    for eta in {0}|{(-r)%D for _,r in entries}:
        yield [(u+(v+eta>=D))%M for u,v in entries]


def check(p,q,order):
    m=q*q
    g=pow(10,order//p,m)
    assert g!=1 and pow(g,p,m)==1 and not (order//p)%p==0
    inp_pure={circular_key([differences(x) for x in prefixes(p,3,i)]) for i in range(1000)}
    out_pure={tuple(prefixes(p,2,i)) for i in range(100)}
    reached=bytearray(p*m);visited_count=0;stats=Counter();failed_fwd=Counter();failed_rev=Counter();failed_fixed=Counter()
    # For a given (a,ell), arbitrary real translation gives width w digit blocks
    # floor((C+eta)+10^w t_j) mod10^w. phase_shapes accounts for eta, not C.
    for a in range(1,m):
        if a%q==0:continue
        for ell in range(p):
            start=(a,ell)
            if reached[a*p+ell]:continue
            A,E=start;step=0;fwd=rev=fix=None
            while not reached[A*p+E]:
                reached[A*p+E]=1
                visited_count+=1
                if fwd is None:
                    vals={circular_key(v) for v in phase_shapes(p,q,g,A,E,2)}
                    if not inp_pure.intersection(vals):fwd=step
                if rev is None or fix is None:
                    active=False;constant=False
                    for bases in phase_shapes(p,q,g,A,E,3):
                        for c in range(1000):
                            bs=tuple(sorted(differences((r+c)%1000) for r in bases))
                            active|=bs in out_pure
                            constant|=bs[0]==bs[-1]
                            if (active or rev is not None) and (constant or fix is not None):break
                        if (active or rev is not None) and (constant or fix is not None):break
                    if not active and rev is None:rev=step
                    if not constant and fix is None:fix=step
                A,E=10*A%m,10*E%p
                step+=1
            assert (A,E)==start
            stats['parameter_orbits']+=1
            if fwd is None:stats['surviving_pure_to_mixed']+=1
            else:failed_fwd[fwd]+=1
            if rev is None:stats['surviving_mixed_to_pure']+=1
            else:failed_rev[rev]+=1
            if fix is None:stats['surviving_mixed_to_stationary']+=1
            else:failed_fixed[fix]+=1
    assert visited_count==p*q*(q-1)
    return dict(p=p,supplier=q,g=g,parameter_pairs=visited_count,counts=dict(stats),
                first_failure_pure_to_mixed=dict(failed_fwd),first_failure_mixed_to_pure=dict(failed_rev),
                first_failure_mixed_to_stationary=dict(failed_fixed))


if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser();a.add_argument('p',type=int);args=a.parse_args()
    cases={7:(127,5334),11:(23,506),13:(599,179101),23:(599,179101)}
    report=check(args.p,*cases[args.p])
    files=[Path(__file__),Path(__file__).with_name('prime_grid.py'),Path(__file__).with_name('mixed_seven_grid.py')]
    report['source_sha256']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    print(json.dumps(report,indent=2))
