#!/usr/bin/env python3
"""Exact near-equality and near-boundary sparse searches at larger dimensions."""
import argparse
import hashlib
import json
import random
import sys
import time
from pathlib import Path
from exact_coefficients import choose, evaluate

sys.set_int_max_str_digits(0)


def positive_composition(total,parts,rng):
    cuts=[0]+sorted(rng.sample(range(1,total),parts-1))+[total]
    return tuple(cuts[i+1]-cuts[i] for i in range(parts))


def weak_composition(total,parts,rng):
    cuts=[-1]+sorted(rng.sample(range(total+parts-1),parts-1))+[total+parts-1]
    return tuple(cuts[i+1]-cuts[i]-1 for i in range(parts))


parser=argparse.ArgumentParser()
parser.add_argument('--dimensions',type=int,nargs='+',required=True)
parser.add_argument('--samples',type=int,default=600)
parser.add_argument('--seed',type=int,default=12168702)
parser.add_argument('--output',required=True)
parser.add_argument('--resume-log')
args=parser.parse_args()
rng=random.Random(args.seed)
path=Path(args.output); summaries=[]
previous={}
if args.resume_log:
    for line in Path(args.resume_log).read_text().splitlines():
        if not line.strip():continue
        record=json.loads(line)
        previous[(record['n'],record['sample'])]=record
with path.open('w') as output:
    for n in args.dimensions:
        choose.cache_clear()
        start=time.monotonic();counts={-1:0,0:0,1:0};mode_counts={}
        best=None;reused=0
        for i in range(args.samples):
            q=rng.randrange(4,7)
            degree=2*n*(n-1)
            mode=i%4
            if mode in (0,1):
                levels=positive_composition(n,q,rng)
                tail=(i//4)%24+2 if mode==0 else rng.randrange(q-1,8*q+1)
                m=(degree-tail,)+weak_composition(tail,q-1,rng)
            else:
                # A first block larger than one makes the RHS vanish at y0=0;
                # keep the first block singleton to search the difficult face.
                levels=(1,)+positive_composition(n-1,q-1,rng)
                first=(i//4)%3
                if mode==2:
                    m=(first,)+positive_composition(degree-first,q-1,rng)
                else:
                    # Concentrate almost all degree on the second active y.
                    tail=rng.randrange(q-2,5*q+1)
                    m=(first,degree-first-tail)+weak_composition(tail,q-2,rng)
            old=previous.get((n,i))
            if old is not None:
                if tuple(old['levels'])!=levels or tuple(old['exponents'])!=m or old['seed']!=args.seed:
                    raise RuntimeError('Resume log does not match the deterministic profile stream')
                counts[old['sign']]+=1;mode_counts[mode]=mode_counts.get(mode,0)+1;reused+=1
                continue
            result=evaluate(levels,m)
            record={'n':n,'levels':levels,'exponents':m,'sample':i,'mode':mode,
                    'seed':args.seed,'sign':result['sign']}
            for name in ('lhs_integer_coefficient','rhs_integer_coefficient','scaled_difference'):
                value=str(result[name]).encode()
                record[name+'_sha256']=hashlib.sha256(value).hexdigest()
            output.write(json.dumps(record)+'\n');output.flush()
            counts[result['sign']]+=1
            mode_counts[mode]=mode_counts.get(mode,0)+1
            den=n**(2*n-2)*result['rhs_integer_coefficient']
            if den and result['scaled_difference'] and (best is None or result['scaled_difference']*best[1] < best[0]*den):
                best=(result['scaled_difference'],den,record)
            if result['sign']<0:
                path.with_suffix('.witness.json').write_text(json.dumps(result,indent=2)+'\n')
                print(json.dumps({'COUNTEREXAMPLE':record}),flush=True)
                raise SystemExit(10)
            if i and i%100==0:
                print(json.dumps({'n':n,'completed':i,'elapsed_seconds':round(time.monotonic()-start,3)}),flush=True)
        item={'n':n,'samples':args.samples,'reused_samples':reused,
              'newly_computed_samples':args.samples-reused,
              'resume_log':args.resume_log,'sign_counts':counts,'mode_counts':mode_counts,
              'elapsed_seconds':round(time.monotonic()-start,3)}
        if best:item['closest_nonzero_relative_gap_profile']=best[2]
        summaries.append(item)
        path.with_suffix('.summary.json').write_text(json.dumps(summaries,indent=2)+'\n')
        print(json.dumps(item),flush=True)
