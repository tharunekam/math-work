"""Check the finite correction bits in the single-seed Rule 30 recurrence."""
from hashlib import sha256
import json
from pathlib import Path

P, H = 16, 19


def run():
    need = {}
    for r in range(P):
        for h in range(r,H+1):
            need.setdefault(2**h+r,[]).append(r)
    values = {}
    left = 1
    mask = (1<<P)-1
    for t in range(max(need)+1):
        for r in need.get(t,[]):
            values[t,r] = (left>>r)&1
        left = ((left<<2)^((left<<1)|left))&mask
    table = [values[2**r+r,r] for r in range(P)]
    cases = 0
    for p in range(1,P+1):
        for b in range(1,p+1):
            for h in range(p-1,H+1):
                age=2*(2**h)-b+p-2**h
                assert values[age,age-2**h] == table[p-b]
                cases += 1
    state, checks=1,0
    for t in range(280):
        for r in need.get(t,[]):
            assert (state>>r)&1 == values[t,r]
            checks += 1
        new=0
        for i in range(2*t+3):
            a=(state>>(i-2))&1 if i>=2 else 0
            b=(state>>(i-1))&1 if i>=1 else 0
            c=(state>>i)&1
            new|=(a ^ int(b or c))<<i
        state=new
    src=Path(__file__).with_name('Rule30FrozenCorrection.lean')
    if not src.is_file():
        src = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / src.name
    print(json.dumps({'source_sha256':sha256(src.read_bytes()).hexdigest(),
       'lag_range':[1,P],'max_exponent':H,'boundary_checks':cases,
       'checks_against_full_spacetime':checks,'fixed_bits': table,'kernel_checked':False},indent=2))


if __name__=='__main__':
    run()
