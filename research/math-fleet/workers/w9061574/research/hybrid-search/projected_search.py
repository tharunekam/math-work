"""Counterexample-guided hybrid phase search with a projected SAT encoding.

All prime-pool claims include recursive Lucas certificates. A negative formula
refutes a specified period and degree only. A positive result requires an
independent, full-period CRT check.
"""
import argparse
import hashlib
import json
import math
import random
import time
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver
from sympy import factorint
from sympy.ntheory import nthroot_mod
from sympy.ntheory.modular import crt


def certify_prime(p, certificates):
    if p in certificates: return certificates[p]['generator']
    if p==2:
        certificates[p]={'generator':1,'factors':{}}
        return 1
    factors={int(q):int(a) for q,a in factorint(p-1).items()}
    assert math.prod(q**a for q,a in factors.items())==p-1
    for q in factors: certify_prime(q,certificates)
    for g in range(2,min(p,65536)):
        if pow(g,p-1,p)==1 and all(math.gcd(pow(g,(p-1)//q,p)-1,p)==1 for q in factors):
            certificates[p]={'generator':g,'factors':factors}
            return g
    raise ValueError(f'No Lucas generator certified for {p}')


def base_order(x,p,T,divisors):
    v=T
    assert pow(x,v,p)==1
    for q in divisors:
        while v%q==0 and pow(x,v//q,p)==1: v//=q
    return v


def discrete_log(p,u,n,a):
    b=math.isqrt(n)+1
    table={}
    x=1
    for j in range(b):
        table.setdefault(x,j); x=x*u%p
    step=pow(x,-1,p); x=a
    for j in range(b+1):
        if x in table:
            value=(j*b+table[x])%n
            assert pow(u,value,p)==a
            return value
        x=x*step%p
    raise ValueError('subgroup logarithm absent')


def prepare(T,D):
    period_primes=list(map(int,factorint(T)))
    product=math.gcd(2**T-1,3**T-1)
    fac={int(q):int(a) for q,a in factorint(product).items()}
    assert math.prod(q**a for q,a in fac.items())==product
    pool=[]; certs={}
    for p in sorted(fac):
        generator=certify_prime(p,certs)
        n=math.lcm(base_order(2,p,T,period_primes),base_order(3,p,T,period_primes))
        index=(p-1)//n; u=pow(generator,index,p)
        a=discrete_log(p,u,n,2); b=discrete_log(p,u,n,3)
        # Full-group discrete log of the required multiplier is (p-1)/2-index*h.
        root_gcd=math.gcd(D,p-1)
        if ((p-1)//2)%math.gcd(index,root_gcd)==0:
            pool.append((p,n,index,u,a,b,root_gcd))
    return fac,certs,pool


def build(rows,pool):
    top=0; mappings=[{} for _ in pool]; clauses=[]
    for k,l in rows:
        cl=[]
        for r,ph in zip(pool,mappings):
            p,n,index,u,a,b,root_gcd=r
            h=(a*k+b*l)%n
            if ((p-1)//2-index*h)%root_gcd: continue
            if h not in ph:
                top+=1; ph[h]=top
            cl.append(ph[h])
        clauses.append(cl)
    for ph in mappings:
        if len(ph)>1:
            e=CardEnc.atmost(list(ph.values()),bound=1,top_id=top,encoding=EncType.seqcounter)
            clauses.extend(e.clauses); top=e.nv
    return clauses,mappings,top


def search(T,D,out,seed,cap,proof):
    if min(T,D,cap)<1: raise ValueError('period, degree and sample size must be positive')
    start=time.monotonic()
    odds=[int(q) for q in factorint(D) if q!=2]
    assert all(T%q==0 for q in odds) and (D%4!=0 or T%4==0)
    def algebra(k,l):
        return (D%4==0 and k%4==2 and l%4==0) or any(k%q==0 and l%q==0 for q in odds)
    fac,certs,pool=prepare(T,D)
    rows=[]; seen=set(); rng=random.Random(seed)
    def add(k,l):
        if (k,l) not in seen and not algebra(k,l):
            seen.add((k,l)); rows.append((k,l))
    for k in range(min(T,24)):
        for delta in [-2,-1,0,1,2]: add(k,(k+delta)%T)
    for _ in range(cap*4):
        if len(rows)>=cap: break
        add(rng.randrange(T),rng.randrange(T))
    dest=out/f'T{T}-D{D}-s{seed}'; dest.mkdir(parents=True,exist_ok=True)
    core={'period':T,'degree':D,'complete_factorization':fac,'prime_certificates':certs,
          'eligible_pool':pool,'seed':seed}
    (dest/'pool.json').write_text(json.dumps(core,separators=(',',':'))+'\n')
    print('pool',T,D,len(fac),len(pool),'rows',len(rows),flush=True)
    rounds=0
    while True:
        clauses,mappings,top=build(rows,pool)
        with Solver(name='cadical195',bootstrap_with=clauses) as solver:
            sat=solver.solve()
            positive=set(solver.get_model() or []) if sat else set()
        if not sat:
            with Solver(name='g4',bootstrap_with=clauses,with_proof=proof) as verify:
                assert not verify.solve()
                if proof:
                    (dest/'proof.drat').write_text('\n'.join(verify.get_proof())+'\n')
                    CNF(from_clauses=clauses).to_file(str(dest/'input.cnf'))
            result={'verdict':'unsat_two_solvers','rows':rows,'variables':top,'clauses':len(clauses),'rounds':rounds}
            break
        phases=[]
        for (p,n,idx,u,a,b,gd),ph in zip(pool,mappings):
            chosen=[h for h,v in ph.items() if v in positive]
            assert len(chosen)<=1
            phases.append(chosen[0] if chosen else next(h for h in range(n) if ((p-1)//2-idx*h)%gd==0))
        def covered(k,l):
            return algebra(k,l) or any((r[4]*k+r[5]*l)%r[1]==h for r,h in zip(pool,phases))
        holes=[]
        for _ in range(8192):
            k,l=rng.randrange(T),rng.randrange(T)
            if (k,l) not in seen and not covered(k,l): holes.append((k,l))
            if len(holes)>=128: break
        if not holes:
            for k in range(T):
                for l in range(T):
                    if not covered(k,l): holes.append((k,l))
                    if len(holes)>=128: break
                if len(holes)>=128: break
        if not holes:
            moduli=[6]; roots=[1]
            for (p,n,idx,u,a,b,gd),h in zip(pool,phases):
                residue=-pow(pow(u,h,p),-1,p)%p
                x0=nthroot_mod(residue,D,p)
                assert x0 is not None and pow(int(x0),D,p)==residue
                moduli.append(p); roots.append(int(x0))
            x,A=map(int,crt(moduli,roots)); x+=A
            assert x>max(moduli) and math.gcd(x,6)==1
            for k in range(T):
                for l in range(T):
                    if not algebra(k,l):
                        assert any((pow(2,k,p)*pow(3,l,p)*pow(x,D,p)+1)%p==0 for p in moduli[1:])
            result={'verdict':'full_period_and_CRT_verified','base':str(x),'phases':phases,'rounds':rounds}
            break
        old=len(rows)
        for k,l in holes: add(k,l)
        assert len(rows)>old
        rounds+=1
        print('refinement',rounds,'rows',len(rows),flush=True)
    result.update(period=T,degree=D,seed=seed,elapsed_seconds=round(time.monotonic()-start,3))
    (dest/'result.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('result',result['verdict'],T,D,rounds,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('period',type=int); p.add_argument('degree',type=int)
    p.add_argument('--seed',type=int,default=203)
    p.add_argument('--cap',type=int,default=384)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--proof',action='store_true')
    a=p.parse_args(); search(a.period,a.degree,a.out,a.seed,a.cap,a.proof)
