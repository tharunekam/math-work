"""Verify independently six candidate subtrees of the global rank-16 optimizer."""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import json
import os
import subprocess
import time

from depth16_global_optimize import prepare, compile_global
from depth15_search import b3, cost
from depth15_hosted import PROBLEM

p,pool=prepare()
stage=Path(os.environ['RUNNER_TEMP'])
stage.mkdir(parents=True,exist_ok=True)
primary=compile_global(p,stage)
alternate=stage/'independent'
other=stage/'pair.cpp'
source=(PROBLEM/'depth15_pair_replay.cpp').read_text()
for before,after in [('max_depth = 15','max_depth = 16'),('max_value = 2200','max_value = 2900')]:
    assert source.count(before)==1
    source=source.replace(before,after)
other.write_text(source+'\n')
subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',str(other),'-o',str(alternate)],check=True)
bound=Fraction(p['threshold'])
rows=[]
for i in [3,7489,10918,19899,28650,38591]:
    seed=pool[i]
    now=time.monotonic()
    a=subprocess.check_output([str(primary),str(bound.numerator),str(bound.denominator),*map(str,seed)],text=True).splitlines()
    first_time=time.monotonic()-now
    now=time.monotonic()
    b=subprocess.check_output([str(alternate),'16',str(bound.numerator),str(bound.denominator),'1',*map(str,seed)],text=True).splitlines()
    second_time=time.monotonic()-now
    levels=list(map(int,b[0].split()))
    assert len(levels)==17 and len(a)==len(b)
    if levels[-1]==0:
        assert len(b)==1 and int(a[0])==sum(levels)
    else:
        assert len(b)==2 and len(a)==2
        for line in [a[1],b[1]]:
            row=list(map(int,line.split()))
            assert len(row)==16 and row==sorted(set(row)) and row[:5]==list(seed) and b3(row) and cost(row)<bound
    rows.append(dict(index=i,seed=seed,primary_nodes=int(a[0]),independent_counts_by_depth=levels,
                     strict_completions=levels[-1],primary_seconds=round(first_time,3),independent_seconds=round(second_time,3)))
    print(i,seed,levels[-1],int(a[0]),round(second_time,3),flush=True)
obj=dict(scope='Six disjoint rank-16 optimizer subtrees independently checked at the fixed initial strict cutoff',
         initial_price=str(bound),pool_sha256=p['remaining_pool_sha256'],
         primary_cpp_sha256=sha256((stage/'depth16.cpp').read_bytes()).hexdigest(),
         independent_cpp_sha256=sha256(other.read_bytes()).hexdigest(),records=rows,
         total_primary_nodes=sum(r['primary_nodes'] for r in rows))
(stage/'pilot-receipt.json').write_text(json.dumps(obj,indent=2)+'\n')
