#!/usr/bin/env python3
"""Reproduce one deeper, sparse six-prime-form diagnostic endpoint.

The default checks the already selected endpoint. --reselect also repeats
the bounded selection procedure, which is not an interval exclusion claim.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import lcm
from pathlib import Path

import sympy

from mass_diagnostics import factor_rows


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--reselect',action='store_true')
    args=parser.parse_args()
    wheel=1
    for d in range(1,32):wheel=lcm(wheel,d)
    start=(10**18+wheel-1)//wheel
    endpoint=11643908285798989200
    assert wheel==72201776446800 and start==13851
    assert endpoint%wheel==0 and endpoint//wheel==161269
    assert endpoint<2**64
    assert all(sympy.isprime(endpoint//d-1) for d in range(1,7))
    if args.reselect:
        selected=[wheel*(start+i) for i in range(200000)
                  if all(sympy.isprime(wheel*(start+i)//d-1) for d in range(1,7))]
        assert selected==[endpoint]
    rows=factor_rows(endpoint,256)
    record={'created_at':datetime.now(timezone.utc).isoformat(),'n':endpoint,
            'wheel':wheel,'t':161269,'window':256,
            'selection':{'anchor':10**18,'start_t':start,'attempts':200000,
                         'offset':147418,'required_prime_forms':[1,2,3,4,5,6],
                         'selection_repeated_this_run':args.reselect},
            'first_pointwise_failure':next((r['k'] for r in rows if r['individual_excess']>0),None),
            'first_mass_excess':next((r['k'] for r in rows if r['twice_mass_minus_budget']>0),None),
            'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope':'One sparse diagnostic endpoint, not an interval or root exclusion theorem.',
            'rows':rows}
    output=Path(__file__).with_name('smooth_mass_endpoint_rows.json')
    output.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({k:v for k,v in record.items() if k!='rows'}))


if __name__=='__main__':main()
