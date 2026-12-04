#!/usr/bin/env python3
"""Check a candidate local energy on longer future-admissible states.

This is a targeted falsification experiment, never a proof of a universal
descent law from finite samples. A final rational dual, if valid, is an exact
no-go certificate for this particular radius, modulus and survival domain.
"""
from fractions import Fraction
import json
from pathlib import Path
import random
import numpy as np
from scipy.optimize import linprog
from potential_search import counts, step

RADIUS = 8
MODULUS = 2
RETURNS = 6
PREFIX_BITS = 2*RETURNS+1
RNG = random.Random(20261204)


def return_step(x):
    return step(step(x))


def survives(x):
    if x & 1 == 0:
        return False
    for _ in range(RETURNS):
        x = return_step(x)
        if x & 1 == 0:
            return False
    return True


def delta(x):
    return counts(return_step(x), RADIUS, MODULUS)-counts(x, RADIUS, MODULUS)


def main():
    xs = [x for x in range(1,1<<17,2) if survives(x)]
    prefixes = [x for x in range(1,1<<PREFIX_BITS,2) if survives(x)]
    records = []
    for iteration in range(12):
        A = np.array([delta(x) for x in xs])
        M = np.column_stack((A,-np.ones(len(xs))))
        c = np.zeros(A.shape[1]+1); c[-1] = 1
        opt = linprog(c, A_ub=M, b_ub=-np.ones(len(xs)), bounds=(0,None), method='highs')
        rec = dict(iteration=iteration, transitions=len(xs), relaxation=float(opt.fun))
        if opt.fun > 1e-8:
            dual = -opt.ineqlin.marginals
            inds = [i for i,v in enumerate(dual) if v>1e-9]
            coeff = [Fraction(float(dual[i])).limit_denominator(10**9) for i in inds]
            balance = [sum(v*int(A[i,j]) for v,i in zip(coeff,inds)) for j in range(A.shape[1])]
            rec['exact_dual_verified'] = all(v>=0 for v in balance) and sum(coeff)>0
            rec['obstruction'] = [dict(x=str(xs[i]), y=str(return_step(xs[i])), coefficient=str(v))
                                  for i,v in zip(inds,coeff)]
            records.append(rec)
            print(json.dumps({k:v for k,v in rec.items() if k!='obstruction'}),flush=True)
            break
        weights = [Fraction(float(v)).limit_denominator(10**6) for v in opt.x[:-1]]
        sparse_weights = [(j,w) for j,w in enumerate(weights) if w]
        rec['candidate_sparse_weights'] = [dict(index=j,value=str(w)) for j,w in sparse_weights]
        exact_training_changes = [sum(w*int(row[j]) for j,w in sparse_weights) for row in A]
        rec['exact_training_strict_descent'] = all(v<0 for v in exact_training_changes)
        rec['exact_worst_training_change'] = str(max(exact_training_changes))
        candidates = []
        # The first 2*RETURNS+1 bits determine all required return parities.
        # A long arbitrary high tail therefore tests exactly the same domain.
        for trial in range(3000):
            prefix = RNG.choice(prefixes)
            tail_bits = RNG.choice([8,16,32,64,128])
            x = prefix | (RNG.getrandbits(tail_bits)<<PREFIX_BITS)
            assert survives(x)
            d = delta(x)
            change = sum(w*int(d[j]) for j,w in sparse_weights)
            if change >= 0:
                candidates.append((x,change))
        rec['exact_counterexamples'] = len(candidates)
        if candidates:
            x,change = max(candidates,key=lambda v:v[1])
            rec['largest_counterexample'] = dict(x=str(x),y=str(return_step(x)),energy_change=str(change),bits=x.bit_length())
            orbit=[x]
            for _ in range(RETURNS):
                orbit.append(return_step(orbit[-1]))
            rec['largest_counterexample']['six_return_orbit']=[str(y) for y in orbit]
            # Keep a varied finite obstruction set, not all random samples.
            xs.extend(x for x,_ in sorted(candidates,key=lambda v:v[1],reverse=True)[:200])
            xs = list(dict.fromkeys(xs))
        else:
            rec['candidate_weights'] = [str(w) for w in weights]
            rec['status'] = 'unfalsified finite candidate; no universal proof'
        records.append(rec)
        print(json.dumps({k:v for k,v in rec.items() if k not in
                          ['candidate_weights','candidate_sparse_weights','largest_counterexample',
                           'exact_worst_training_change']}),flush=True)
        if not candidates:
            break
    out=dict(radius=RADIUS,spatial_modulus=MODULUS,required_successful_returns=RETURNS,
             random_seed=20261204,records=records,
             scope='Only the stated local-energy class; no Q01 proof or disproof.')
    Path(__file__).with_name('conditioned-potential-search.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    main()
