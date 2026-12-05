"""Replay the Pratt graph and the ordinary-shell budget in the landed prime-circle proof."""
import hashlib
import json
import math
import re
from pathlib import Path


def prime_graph(source):
    graph = source.split('namespace Erdos473MatchingPrimeDAG',1)[1].split('def size : ℕ',1)[0]
    primes = []
    factor_tests = 0
    for p_text, a_text, children in re.findall(r'^\((\d+),(\d+),\[([\d,]*)\]\)',graph,re.M):
        p, a = int(p_text), int(a_text)
        ids = list(map(int,children.split(','))) if children else []
        assert all(0 <= k < len(primes) for k in ids)
        if p == 2: assert not ids
        else:
            factors = [primes[i] for i in ids]
            assert 1 < p and math.prod(factors) == p-1 and p-1 < 2**96
            assert pow(a,p-1,p) == 1
            for q in set(factors):
                assert pow(a,(p-1)//q,p) != 1
                factor_tests += 1
        primes.append(p)
    assert len(primes) == 4722 and len(set(primes)) == len(primes)
    return {'rows':len(primes),'largest_prime':max(primes),'distinct_factor_tests':factor_tests}


def shell_budget(source):
    coefficients = source.split('namespace Erdos473RatioCoefficients',1)[1]
    packed = int(re.search(r'def packed : ℕ := (0x[0-9a-fA-F]+)',coefficients)[1],16)
    cap = 125000
    # sum c_j floor(m/j) is the prefix sum of increments at multiples of j.
    diff = [0]*(cap+1)
    for j in range(1,901):
        coeff = (((packed>>(15*j))&32767)-10000)*j
        if coeff:
            for multiple in range(j,cap+1,j): diff[multiple] += coeff
    for m in range(1,cap+1): diff[m] += diff[m-1]
    def ext(j): return diff[j] + (10000 if j==0 else 0)
    weights = [25,26,28,30,32,35,38,42,46,52,59]
    total = 0
    milestones = {int(b)*1000:int(v) for b,v in re.findall(r'def c\d+ : cumulative (\d+) = (\d+)',source) if int(b)>0}
    checked = 0
    for m in range(1,cap+1):
        mm = m*(m+1)
        weight = next((w for j,w in enumerate(weights) if mm<=10**j),68)
        u,v = 33*m//34,(33*(m+1)-1)//34
        excess = max(0,diff[m]-min(ext(u),ext(v)))
        total += excess*weight*100000000//(10*mm)+1
        if m in milestones:
            assert total == milestones[m], (m,total,milestones[m])
            checked += 1
    assert checked == 25 and total == 12368280909 and total <= 12400000000
    return {'rows':cap,'checked_intermediate_sums':checked,'exact_budget':total,
            'bound':12400000000,'slack':12400000000-total}

if __name__=='__main__':
    raw = Path(__file__).with_name('proof.lean').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d'
    source = raw.decode()
    print(json.dumps({'primality':prime_graph(source),'ordinary_shells':shell_budget(source)},indent=2))
