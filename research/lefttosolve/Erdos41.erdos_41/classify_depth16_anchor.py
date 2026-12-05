"""Exhaust weak 154/243 rows at depth 16, conditioning on the forced ninth term 462."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
import subprocess
import time

PRICE=Fraction(154,243)
HERE=Path(__file__).resolve().parent
BINARY=HERE/'classify_depth16_anchor'
RECEIPT=HERE/'depth16-anchor-progress.json'
def sums(row):
    return len({a+b+c for a,b,c in combinations_with_replacement(row,3)})
def native(n,p,q,at,prefix=()):
    run=subprocess.run([str(BINARY),str(n),str(p),str(q),str(at),*map(str,prefix)],text=True,capture_output=True,check=True)
    counts=None;fifteen=[];sixteen=[]
    for line in run.stdout.splitlines():
        kind,*items=line.split()
        numbers=list(map(int,items))
        if kind=='levels':counts=numbers
        elif kind=='row15':fifteen.append(numbers)
        elif kind=='row':sixteen.append(numbers)
        else:raise ValueError('invalid native response')
    assert counts is not None and len(counts)==n
    return counts,fifteen,sixteen
def direct(n,p,q,at):
    anchor=p*at**3//q
    rows=[(0,)]
    for i in range(2,n+1):
        cap=(p*i**3-(i<at))//q
        vals=lambda row:[anchor] if i==at else range(row[-1]+1,cap+1)
        rows=[row+(x,) for row in rows for x in vals(row)
              if x>row[-1] and x<=cap and sums(row+(x,))==comb(i+2,3)]
    return len(rows)
def accepted(row):
    return (row==sorted(set(row)) and row[0]==0 and row[8]==462
            and sums(row)==comb(len(row)+2,3)
            and max(Fraction(a,i**3) for i,a in enumerate(row,1))==PRICE)
def work():
    calibration=[]
    for n,p,q,at in [(3,1,8,2),(3,1,2,2),(4,1,4,4),(4,1,3,3),(5,1,2,2),(6,8,27,3)]:
        levels,_,_=native(n,p,q,at)
        explicit=direct(n,p,q,at)
        assert levels[-1]==explicit
        calibration.append([n,p,q,at,explicit])
    pool=[(0,a,b) for a in range(1,6) for b in range(a+1,18) if sums((0,a,b))==10]
    assert len(pool)==58
    source=sha256((HERE/'classify_depth16_anchor.cpp').read_bytes()).hexdigest()
    config={'threshold':'154/243','anchor_index':9,'anchor_value':462,'deterministic_seed_count':len(pool),
        'seed_pool_sha256':sha256(json.dumps(pool,separators=(',',':')).encode()).hexdigest(),
        'native_source_sha256':source,'driver_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'binary_sha256':sha256(BINARY.read_bytes()).hexdigest(),'calibration':calibration,
        'compiler':subprocess.check_output(['c++','--version'],text=True).splitlines()[0]}
    if RECEIPT.exists():
        state=json.loads(RECEIPT.read_text())
        assert state['config']==config
    else:
        state={'config':config,'next_seed':0,'counts_depth3_to_16':[0]*14,'row15':[],
               'row16_sample':[],'active_seconds':0,'complete':False}
    while state['next_seed']<len(pool):
        idx=state['next_seed'];t=time.monotonic()
        levels,lower,upper=native(16,154,243,9,pool[idx])
        assert levels[2]==1 and len(lower)==levels[14] and len(upper)==min(3,levels[15])
        for row in lower+upper:assert tuple(row[:3])==pool[idx] and accepted(row)
        state['counts_depth3_to_16']=[x+y for x,y in zip(state['counts_depth3_to_16'],levels[2:])]
        state['row15'].extend(lower);state['row16_sample'].extend(upper)
        state['next_seed']+=1
        state['active_seconds']=round(state['active_seconds']+time.monotonic()-t,3)
        state['complete']=state['next_seed']==len(pool)
        temp=RECEIPT.with_suffix('.tmp');temp.write_text(json.dumps(state,indent=2)+'\n');temp.replace(RECEIPT)
        print(idx+1,pool[idx],state['counts_depth3_to_16'][-2:],state['active_seconds'],flush=True)
if __name__=='__main__':work()
