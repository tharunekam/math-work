"""Regenerate an entire second-largest-prime obstruction with three-position families."""
import argparse
from fractions import Fraction
import json
from math import gcd, prod
from pathlib import Path
import subprocess
import sys
import tempfile
from plan import primes


def run(*command, capture=False):
    out = subprocess.run(list(map(str,command)),check=True,capture_output=capture,text=True)
    return out.stdout


def fib(n):
    a,b=0,1
    for _ in range(n):
        a,b=b,a+b
    return a


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--samples',type=int,default=8192)
    parser.add_argument('--rounds',type=int,default=36)
    parser.add_argument('--node-limit',type=int,default=30000)
    parser.add_argument('--python-peaks',action='store_true')
    options=parser.parse_args()
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        run(sys.executable,here/'plan.py',options.bound,work/'plan')
        spec=json.loads((work/'plan'/'plan.json').read_text())
        plan_args=[sys.executable,here/'peel.py',work/'plan'/'plan.json',work/'reduced']
        if not options.python_peaks:
            run('cc','-std=c11','-O3','-fPIC','-shared',here/'triple_peak.c','-o',work/'peak.so')
            plan_args+=['--library',work/'peak.so']
        run(*plan_args,capture=True)
        run(sys.executable,here/'build.py',here.parent.parent/'weighted-core.cpp',work/'solver.cpp')
        run('c++','-std=c++17','-O3',work/'solver.cpp','-o',work/'solver')
        blocks=[]
        known={}
        for ell, stride in spec['steps'].items():
            reduced=work/'reduced'/f'{ell}.txt'
            record=json.loads((work/'reduced'/f'{ell}.json').read_text())
            results=[]
            for parity in (0,1):
                key=(reduced.read_bytes(),parity)
                if key not in known:
                    report=run(work/'solver',options.samples,parity,47,reduced,100000000,
                               options.rounds,options.node_limit,capture=True)
                    data={k:int(v) for k,v in (field.split('=') for field in report.split())}
                    assert data['cover']==0, (ell,parity,data)
                    known[key]=data
                results.append(known[key])
            blocks.append({'ell':int(ell),'stride':stride,'reduction':record,'parities':results})
        family_gcd=gcd(*spec['steps'].values())
        factorization={p:0 for p in primes(1103) if fib(family_gcd)%p==0}
        t=fib(family_gcd)
        for p in factorization:
            while t%p==0:
                t//=p
                factorization[p]+=1
        assert t==1 and family_gcd==48
        necessary_second=next(p for p in primes(2*options.bound) if p>options.bound)
        baseline=primes(2203)
        assert 2203 in baseline and not any(2200<p<2203 for p in baseline)
        odd_minimal=baseline[1:24]+[necessary_second,2203]
        assert odd_minimal==sorted(set(odd_minimal))
        out={**spec,'pairs_per_parity':options.samples,'weighted_rounds':options.rounds,
             'distinct_finite_searches':len(known),'blocks':blocks,
             'fib_gcd':fib(family_gcd),'fib_gcd_factors':factorization,
             'minimum_second_prime':necessary_second,'previous_minimum_largest':2203,
             'minimum_odd_radical_given_25_primes':prod(odd_minimal)}
        options.output.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    main()
