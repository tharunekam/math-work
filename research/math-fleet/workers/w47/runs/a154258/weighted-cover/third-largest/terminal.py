"""Eliminate full period factors using simultaneous terminal lifts of the ordinary small primes."""
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import sys,json,ctypes
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'second-largest'/'triples'))
import peel
from plan import primes,period

def terminal(bound):
    base={q:period(q) for q in primes(bound) if q>2}
    L=lcm(6,*base.values())
    # The two-extra-prime Cassini argument restricts both full periods to divisors of 12L.
    cap=12*L
    accepted=[]
    for p in primes(max(base.values())):
        pk=p
        while cap%pk==0:
            lower=pk//p
            if 6%pk!=0:
                H=L
                while H%p==0:H//=p
                H*=lower
                group=sorted(q for q in base if H%base[q]!=0)
                costs={q:peel.cost(q,base[q]//gcd(base[q],H),0) for q in group}
                total=sum(costs.values(),Fraction(0))
                if total+Fraction(4,p)<1:
                    accepted.append(dict(p=p,power=pk,H=H,group=group,
                                         small_costs={q:str(x) for q,x in costs.items()},
                                         total=str(total),slack=str(1-total-Fraction(4,p))))
                    break
            pk*=p
    reduced=cap
    for row in accepted:
        p=row['p'];pk=row['power']
        while reduced%pk==0:reduced//=p
    return {'bound':bound,'L':L,'period_limit':cap,'eliminations':accepted,'reduced_limit':reduced}

if __name__=='__main__':
    if len(sys.argv)>2:
        peel.library=ctypes.CDLL(str(Path(sys.argv[2]).resolve()))
        peel.library.triple_peak.argtypes=[ctypes.POINTER(ctypes.c_int)]+[ctypes.c_int]*4
    print(json.dumps(terminal(int(sys.argv[1])),indent=2))
