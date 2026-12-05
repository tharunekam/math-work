"""Independent pole permutations and full finite-field derivative fibres for Gold ratios."""
import importlib.util
import json
import math
from pathlib import Path

spec=importlib.util.spec_from_file_location("binary",Path(__file__).with_name("consecutive-rational.py"))
binary=importlib.util.module_from_spec(spec)
spec.loader.exec_module(binary)


def signs_of_poles(s,g):
    # Enumerate the roots of the outer pole polynomial directly in GF(2^s).
    exp,log=binary.field_log_tables(s)
    N=len(exp)
    def frob(x,k):
        return exp[(log[x]<<k)%N] if x else 0
    def trace(x):
        v=0
        for i in range(0,s,g):
            v^=frob(x,i)
        return v
    tags=[x for x in range(2**s) if trace(x)==1]
    assert len(tags)==2**(s-g)
    seen=set()
    cycles=[]
    for x in tags:
        if x in seen:
            continue
        cycle=[]
        while x not in seen:
            assert x in tags
            seen.add(x)
            cycle.append(x)
            x=frob(x,1)
        cycles.append(len(cycle))
    return sorted(cycles),(len(tags)-len(cycles))%2


def main():
    fields={m:binary.field_log_tables(m) for m in range(2,12)}
    result=[]
    for s in range(2,10):
        for r in range(1,s):
            a,b=2**r+1,2**s+1
            if math.gcd(a,b)!=1:
                continue
            g=math.gcd(r,s)
            L=a*2**(s-g)
            cycles,pole_sign=signs_of_poles(s,g)
            assert pole_sign==int((r,s) in ((1,2),(2,4)))
            trials=[]
            for m,(exp,log) in fields.items():
                N=len(exp)
                if math.gcd(b,N)!=1:
                    continue
                d=a*pow(b,-1,N)%N
                powers=[0]+[exp[d*log[x]%N] for x in range(1,N+1)]
                counts=[0]*(N+1)
                for x,px in enumerate(powers):
                    counts[px^powers[x^1]]+=1
                maximum=max(counts)
                eventual=(L-2*(pole_sign*(m%2)))*2**math.gcd(g,m)
                assert maximum<=eventual
                trials.append(dict(m=m,d=d,observed=maximum,eventual=eventual))
            result.append(dict(r=r,s=s,a=a,b=b,g=g,outer_degree=L,
                               pole_cycles=cycles,binary_pole_sign=pole_sign,trials=trials))
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
