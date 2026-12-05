"""Replay the two-extra-prime obstruction from source, verifying six finite searches."""
import argparse
import ctypes
from fractions import Fraction
import json
from math import gcd,lcm,prod
from pathlib import Path
import subprocess
import tempfile
from terminal import terminal,peel,period,primes
from short_periods import catalog
from short_caps import evaluate

def run(bound,folder,executable):
    T=terminal(bound)
    base={p:period(p) for p in primes(bound) if p>2}
    M=T['reduced_limit']
    remaining=set(base)
    removals=[]
    for row in T['eliminations']:
        small=sorted(remaining&set(row['group']))
        if not small:continue
        outside=lcm(M,6,*(base[p] for p in remaining-set(small)))
        vals={p:peel.cost(p,base[p]//gcd(outside,base[p]),0) for p in small}
        total=sum(vals.values(),Fraction(0))
        assert total<1
        removals.append(dict(group=small,H=outside,costs={p:str(c) for p,c in vals.items()},total=str(total)))
        remaining.difference_update(small)
    core=sorted(remaining)
    assert core==sorted(p for p in base if M%base[p]==0)
    corefile=folder/'core.txt'
    corefile.write_text(''.join(f'{p}\n' for p in core))
    S=catalog(M,504,503)
    C=evaluate(S,128,504)
    tests=[]
    for x in C:
        parity=x['parity']
        for local,global_ in [(4,0),(2,x['short_max']),(0,x['two_short_max'])]:
            args=[str(y) for y in [executable,128,parity,47,corefile,100000000,32,504,local,global_]]
            out=subprocess.run(args,check=True,capture_output=True,text=True).stdout
            data={k:int(v) for k,v in (field.split('=') for field in out.split())}
            assert data['cover']==0 and data['pairs']==x['sample_count'] and data['primes']==len(core),data
            assert data['parity']==parity and data['local']==local and data['global']==global_
            print(bound,parity,local,global_,data['nodes'],flush=True)
            tests.append(data)
    return {'bound':bound,'ordinary_odd_primes':len(base),'min_extra_primes':[503,2309],
            'terminal':T,'restoration':removals,'core':core,'short_catalog':S,'short_caps':C,'searches':tests}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int);parser.add_argument('out',type=Path)
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        so=work/'peaks.so';exe=work/'blocks'
        subprocess.run(['cc','-O3','-std=c11','-fPIC','-shared',str(here.parent/'second-largest/triples/triple_peak.c'),'-o',str(so)],check=True)
        peel.library=ctypes.CDLL(str(so))
        peel.library.triple_peak.argtypes=[ctypes.POINTER(ctypes.c_int)]+[ctypes.c_int]*4
        subprocess.run(['c++','-O3','-std=c++17',str(here/'block_solver.cpp'),'-o',str(exe)],check=True)
        receipt=run(args.bound,work,exe)
        args.out.write_text(json.dumps(receipt,indent=2)+'\n')
