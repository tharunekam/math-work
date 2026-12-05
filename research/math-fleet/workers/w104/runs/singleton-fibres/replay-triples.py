"""Recompute the Pell candidate set and check all six original field inputs per row."""
import csv
import json
import math
import runpy
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
field=runpy.run_path(sys.argv[1] if len(sys.argv)>1 else str(HERE.parent/'fixed-cores-finite/verify.py'))
pell=runpy.run_path(str(HERE/'verify-smooth-lengths.py'))['enumerate_lengths']
primes=[2,3,5,7,11,13]
all_lengths=pell(primes)
lengths={k for k in all_lengths if k>2 and k%3}
stored=json.loads((HERE/'pell-thirteen.json').read_text())
assert set(stored['eligible_nonGold'])==lengths
assert {int(k):tuple(v) for k,v in stored['pell_certificates'].items()}==all_lengths
selection={int(k):p for k,p in json.loads((HERE/'selection.json').read_text()).items()}
assert set(selection)==lengths
counts={}
for p in sorted(set(selection.values())):
    assert p>13 and all(p%i for i in range(2,math.isqrt(p)+1))
    q=1<<p
    period=q*q-1
    lengths_p=[k for k in lengths if selection[k]==p]
    assert all(math.gcd(p,k)==1 for k in lengths_p)
    expected={(s,k%(3*p)) for k in lengths_p for s in range(2,2*p,2)}
    actual=set()
    with (HERE/f'p{p}.csv').open() as f:
        for row in csv.reader(f):
            degree,low,s,k,d,output,*points=map(int,row)
            assert degree==p and (s,k) in expected-actual
            actual.add((s,k))
            mod=field['check_mod'](p,low)
            def mul(x,y):
                return field['mul'](x,y,mod)
            def tower(u,v):
                a,b=u;c,e=v
                return mul(a,c)^mul(b,e),mul(a,e)^mul(b,c)^mul(b,e)
            def power(u,index):
                val=(1,0)
                for bit in bin(index)[2:]:
                    val=tower(val,val)
                    if bit=='1':val=tower(val,u)
                return val
            radix=1<<s
            for actual_length in lengths_p:
                if actual_length%(3*p)==k:
                    reduced=((pow(radix,actual_length,(radix-1)*period)-1)//(radix-1))%period
                    assert reduced==d
            seen=set()
            for point in points:
                a,b=divmod(point,2)
                assert 0<=a<q
                for x in ((a,b),(a^1,b)):
                    assert x not in seen
                    seen.add(x)
                    u,v=power(x,d),power((x[0]^1,x[1]),d)
                    assert (u[0]^v[0],u[1]^v[1])==(output,0)
            assert len(seen)==6
    assert expected==actual
    counts[p]=len(actual)
print(json.dumps(dict(eligible_lengths=len(lengths),maximum_length=max(lengths),rows_by_field=counts,
                      six_input_rows=sum(counts.values()),original_input_values=6*sum(counts.values()),verified=True),indent=2))
