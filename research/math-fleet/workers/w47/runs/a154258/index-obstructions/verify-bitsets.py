"""Replay exact residue filters as integer bitsets over all free squared indices."""
from pathlib import Path
from functools import reduce
import importlib.util
import json, math, operator, sys

packet, input_file = map(Path,sys.argv[1:])
s = importlib.util.spec_from_file_location("older_checker",Path(__file__).with_name("verify.py"))
older = importlib.util.module_from_spec(s)
s.loader.exec_module(older)
validate = older.primes(packet)

def verify(cert):
    T,parity=cert["period"],cert["parity"]
    assert T%3==0 and parity in (0,1)
    residues=cert["primeResidues"]
    ps=[int(p) for p,_,_ in residues]
    assert len(set(ps))==len(ps) and all(p>2 for p in ps)
    modulus=2*math.prod(ps)
    residue=int(cert["groundResidue"])
    assert int(cert["groundModulus"])==modulus and 0<=residue<modulus and residue%2==parity
    columns=[]
    for (p0,m,a0),p in zip(residues,ps):
        a=int(a0);validate(p)
        assert T%m==0 and residue%p==a
        fib=older.fib_period(p,m)
        base={}
        for index,value in enumerate(fib):
            z=value*value%p
            base[z]=base.get(z,0)|(1<<index)
        # Repeated copies occupy disjoint bits, so multiplication makes no carries.
        repeated=((1<<T)-1)//((1<<m)-1)
        columns.append((m,fib,p,a,{value:bits*repeated for value,bits in base.items()}))
    full=(1<<T)-1
    even_sum=sum(1<<k for k in range(0,T,3))
    odd_sum=full^even_sum
    good=0
    active_squared=0
    dead_linear=[]
    for i in range(T):
        if parity: active=odd_sum if i%3 else 0
        else: active=even_sum if i%3 else odd_sum
        for m,fib,p,a,labels in columns:
            active &= ~labels.get((a-fib[i%m])%p,0)
        good+=active.bit_count()
        active_squared |= active
        if not active: dead_linear.append(i)
    dead_squared=[j for j in range(T) if not ((active_squared>>j)&1)]
    assert good==cert["eligibleSurvivingPairs"]
    for name,dead in (("Linear",dead_linear),("Squared",dead_squared)):
        assert dead==cert["blocked"+name]
        d=set(dead)
        h=cert["excluded"+name+"Through"]
        assert all(i%T in d for i in range(2,h+1)) and (h+1)%T not in d
    q=int(cert["auxiliaryPrime"]);qperiod=cert["auxiliaryPeriod"]
    validate(q) if q<200000 else None
    assert q==433494437 and all(q%k for k in range(2,math.isqrt(q)+1))
    f=older.fib_period(q,qperiod)
    sums={(x+y*y)%q for x in set(f) for y in set(f)}
    blocked={(p+x)%q for p in ps for x in sums}
    r,M=int(cert["residue"]),int(cert["modulus"])
    assert len(blocked)==cert["forbiddenCount"] and r%q not in blocked
    assert M==q*modulus and 0<=r<M and r%modulus==residue and r%q==int(cert["auxiliaryResidue"])
    i,j=cert["seed"]
    assert i>=2 and j>=2 and (i%3 or j%3) and (1+int(bool(i%3))+int(bool(j%3)))%2==parity
    assert all((a-fib[i%m]-fib[j%m]**2)%p for m,fib,p,a,_ in columns)
    assert (r-f[i%qperiod]-f[j%qperiod]**2)%q
    return dict(parity=parity,period=T,linear_through=cert["excludedLinearThrough"],
                squared_through=cert["excludedSquaredThrough"],seed=[i,j],
                eligible_pairs=good,forbidden_auxiliary_values=len(blocked),all_checks="passed")

print(json.dumps([verify(c) for c in json.loads(input_file.read_text())],indent=2))
