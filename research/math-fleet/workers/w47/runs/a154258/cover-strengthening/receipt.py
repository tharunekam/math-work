"""Bind completed runs to their source and exact ordered Fibonacci witness sets."""
import hashlib
import json
from math import prod, isqrt
from pathlib import Path
import subprocess


def sha(data):
    return hashlib.sha256(data).hexdigest()


def shift_digest(height,parity):
    fib=[1,2]
    while fib[-1]<height:
        fib.append(fib[-1]+fib[-2])
    shifts=sorted({s+t*t for s in fib for t in fib if s+t*t<=height and
                   (s%2 or t%2) and (s+t*t)%2!=parity})
    return len(shifts),sha(json.dumps(shifts,separators=(',',':')).encode())


if __name__=='__main__':
    directory=Path(__file__).resolve().parent
    runs=[]
    for p in sorted((*directory.glob('even*.json'),*directory.glob('odd*.json'))):
        r=json.loads(p.read_text())
        prog='wide' if '-wide' in p.name else 'cover512'
        height=r.get('height',r.get('limit'))
        count,digest=shift_digest(height,r['parity'])
        assert count==r['shift_count'] and not r['feasible']
        args=[height,r['parity'],r['budget']]+([512] if prog=='cover512' else [])+[r['fallback']]
        runs.append(dict(receipt=p.name,stdout_sha256=sha(p.read_bytes()),program=prog,
                         arguments=args,shift_list_sha256=digest,exit_status=0))
    bound=min(max(json.loads((directory/s['receipt']).read_text())['budget']
                  for s in runs if s['arguments'][1]==parity) for parity in [0,1])+1
    minimal=[]
    q=3
    while len(minimal)<bound:
        if all(q%d for d in range(2,isqrt(q)+1)):
            minimal.append(q)
        q+=2
    aggregate=dict(necessary_odd_primes=bound, smallest_odd_primes=minimal,
        least_possible_odd_radical=str(prod(minimal)),
        compiler=subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
        compile_flags=['-std=c++20','-O3','-march=native'],
        sources={name:sha((directory/name).read_bytes()) for name in ['cover512.cpp','wide.cpp','validate.py']},
        runs=runs, validation=json.loads((directory/'validation.json').read_text()))
    (directory/'receipt.json').write_text(json.dumps(aggregate,indent=2)+'\n')
    print(bound)
