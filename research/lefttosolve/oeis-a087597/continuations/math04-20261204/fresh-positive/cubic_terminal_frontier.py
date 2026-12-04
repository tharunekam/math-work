"""Run all normalized cubic coefficients for every positive odd terminal root in a fixed interval."""
import argparse
import hashlib
import json
import sys
from collections import Counter
from math import isqrt
from pathlib import Path
from subprocess import check_output

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'pell'))
from inverse_cubic import read_signed
from inverse_cubic_shifts import divisors
from primitive_cubic import exact_check


def run(N):
    binary=here/'.quintic-terminals'
    rows=[tuple(map(int,row.split())) for row in check_output([str(binary),'1',str(N)],text=True).splitlines()]
    counts=Counter();hits=[]
    for s0,r0,low,a0 in rows:
        assert read_signed((9-8*a0-r0*r0)//8,a0)==(5*s0*(s0+1),low)
        for top,lead in [(2,4),(5,2),(8,8)]:
            for shift in range(3):
                magnitude=lead*10**shift
                if magnitude%4:continue
                for r3 in (magnitude,-magnitude):
                    for d2 in range(10):
                        b3,d3=read_signed(-r0*r3//4,d2)
                        if b3%10:continue
                        counts['seam_choices']+=1
                        product=b3//10
                        for s2 in divisors(product):
                            s1=product//s2
                            counts['positive_divisor_pairs']+=1
                            hits+=exact_check(s0,r0,low,a0,r3,s1,s2,d2,d3,top,counts)
    M=(isqrt((N*N+1)//10)-1)//2
    assert 9+40*M*(M+1)<=N*N<9+40*(M+1)*(M+2)
    sources=[Path(__file__),here/'quintic_terminals.cpp',here.parent/'pell/primitive_cubic.py',
             here.parent/'pell/inverse_cubic.py',here.parent/'pell/inverse_cubic_shifts.py']
    return dict(r0_interval=[1,N],s0_full_interval=[0,M],terminal_rows=rows,number_of_rows=len(rows),
                distinct_terminal_indices=len({row[0] for row in rows}),
                normalized_leading_shift_interval=[0,2],other_coefficients_unbounded=True,
                counts=counts,hits=hits,full_target_checked=False,
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources})


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('upper',type=int);a=p.parse_args();print(json.dumps(run(a.upper),indent=2))
