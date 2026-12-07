"""Search complete prime pools for a periodic hybrid cover of Erdős 203.

The unknown for a prime is a single full modular fiber of (k,l), and the
multiplier must be a Dth power. A satisfiable finite sample is never reported
as a certificate for the infinite problem.
"""
import argparse
import json
import math
import random
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from sympy import factorint, isprime, n_order, primitive_root


def pool_for(period, degree):
    g = math.gcd(2**period - 1, 3**period - 1)
    factors = {int(p): int(e) for p, e in factorint(g).items()}
    assert math.prod(p**k for p,k in factors.items()) == g
    assert all(isprime(p) for p in factors)
    pool = []
    for p in sorted(factors):
        o2, o3 = int(n_order(2,p)), int(n_order(3,p))
        order = math.lcm(o2, o3)
        assert period % order == 0
        u = pow(int(primitive_root(p)), (p-1)//order, p)
        elem = [1]
        for _ in range(order-1):
            elem.append(elem[-1]*u%p)
        assert len(set(elem)) == order and elem[-1]*u%p == 1
        a, b = elem.index(2), elem.index(3)
        allowed = [h for h, v in enumerate(elem)
                   if pow(-pow(v,-1,p) % p, (p-1)//math.gcd(degree,p-1), p)==1]
        if allowed:
            pool.append(dict(p=p, order=order, a=a,b=b, allowed=allowed))
    return factors, pool


def run(period, degree, seed, cap, where):
    start = time.monotonic()
    odd = [int(q) for q in factorint(degree) if q != 2]
    assert all(period%q == 0 for q in odd)
    assert degree%4 != 0 or period%4 == 0
    factors, pool = pool_for(period, degree)
    rng = random.Random(seed)
    vtop = 0
    slots = []
    init = []
    for r in pool:
        spec = {}
        for h in r['allowed']:
            vtop += 1
            spec[h] = vtop
        if len(spec)>1:
            enc=CardEnc.atmost(list(spec.values()),bound=1,top_id=vtop,encoding=EncType.seqcounter)
            vtop=enc.nv
            init.extend(enc.clauses)
        init.append(list(spec.values()))
        slots.append(spec)
    rows=[]
    seen=set()
    def consider(k,l):
        if any(k%q==0 and l%q==0 for q in odd):
            return
        if degree%4==0 and k%4==2 and l%4==0:
            return
        if (k,l) not in seen:
            seen.add((k,l))
            rows.append((k,l))
    # Distinct diagonal differences probe the parts missed by the algebraic factors.
    for offset in range(-4,5):
        for t in range(min(period,36)):
            consider((t+offset)%period,t)
    for _ in range(cap*2):
        consider(rng.randrange(period),rng.randrange(period))
        if len(rows)>=cap: break
    def clause(row):
        k,l=row
        return [v for r,s in zip(pool,slots) if (v:=s.get((r['a']*k+r['b']*l)%r['order'])) is not None]
    clauses=list(init)
    added=0
    verdict='sample_sat'
    with Solver(name='g4',bootstrap_with=init) as solver:
        for end in range(32,len(rows)+32,32):
            new=rows[added:min(end,len(rows))]
            for row in new:
                cl=clause(row)
                clauses.append(cl)
                solver.add_clause(cl)
            added+=len(new)
            if not solver.solve():
                verdict='sample_unsat'
                break
        rounds=0
        if verdict=='sample_sat':
            # A positive model for a sample is refined by concrete holes.
            # Every residue is tested before accepting a potential full cover.
            seen=set(rows[:added])
            while True:
                chosen=set(solver.get_model())
                phases=[next(h for h,v in s.items() if v in chosen) for s in slots]
                holes=[]
                for k in range(period):
                    for l in range(period):
                        if any(k%q==0 and l%q==0 for q in odd): continue
                        if degree%4==0 and k%4==2 and l%4==0: continue
                        if all((r['a']*k+r['b']*l)%r['order']!=h for r,h in zip(pool,phases)):
                            holes.append((k,l))
                            if len(holes)>=64: break
                    if len(holes)>=64: break
                if not holes:
                    verdict='certified_modular_phases'
                    break
                for row in holes:
                    assert row not in seen
                    seen.add(row)
                    cl=clause(row)
                    clauses.append(cl)
                    solver.add_clause(cl)
                rows=rows[:added]+holes
                added=len(rows)
                rounds+=1
                if not solver.solve():
                    verdict='sample_unsat'
                    break
        if verdict=='sample_unsat':
            with Solver(name='cadical195',bootstrap_with=clauses) as s2:
                assert not s2.solve()
            phases=None
            holes=None
    if verdict=='certified_modular_phases':
        from sympy.ntheory.modular import crt
        from sympy.ntheory import nthroot_mod
        moduli,roots=[6],[1]
        for r,h in zip(pool,phases):
            p=r['p']
            gen=pow(int(primitive_root(p)),(p-1)//r['order'],p)
            b=-pow(pow(gen,h,p),-1,p)%p
            root=nthroot_mod(b,degree,p)
            assert root is not None and pow(int(root),degree,p)==b
            moduli.append(p); roots.append(int(root))
        x,mod=map(int,crt(moduli,roots))
        x+=mod
        assert math.gcd(x,6)==1 and x>max(moduli)
        for k in range(period):
            for l in range(period):
                if any(k%q==0 and l%q==0 for q in odd): continue
                if degree%4==0 and k%4==2 and l%4==0: continue
                assert any((pow(2,k,p)*pow(3,l,p)*pow(x,degree,p)+1)%p==0 for p in moduli[1:])
    else:
        x=None
    result=dict(period=period,degree=degree,seed=seed,verdict=verdict,
                complete_prime_pool=sorted(factors),eligible_prime_count=len(pool),
                sample_rows_used=added,variables=vtop,clauses=len(clauses),
                rows=rows[:added],phases=phases,explicit_holes=holes,CRT_base=x,refinement_rounds=rounds,
                elapsed_seconds=round(time.monotonic()-start,4))
    where.mkdir(exist_ok=True,parents=True)
    (where/f'T{period}-D{degree}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['rows','complete_prime_pool','phases']}),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('period',type=int)
    cli.add_argument('degree',type=int)
    cli.add_argument('--seed',type=int,default=203)
    cli.add_argument('--cap',type=int,default=480)
    cli.add_argument('--out',type=Path,required=True)
    args=cli.parse_args()
    run(args.period,args.degree,args.seed,args.cap,args.out)
