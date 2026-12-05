"""Reconstruct each new specialization and repeat its norm enumeration independently."""
import json,sys
from pathlib import Path
from math import prod,isqrt
import higher_descent as hd
from pell_fibers import records
from integral_classes import solve
root=Path(__file__).resolve().parent

def check(seed,index,ex):
    t,s=seed,{4:27,47:274}[seed]
    for j in range(index):t,s=1057*t+184*s+736,6072*t+1057*s+4232
    r=json.loads((root/f'higher-descent-{seed}-{index}.json').read_text());assert r['t']==t and r['s']==s and s*s==33*t*t+46*t+17;rr=hd.descent(t,s);rr['integral']=solve(rr);assert r==rr
    expected=json.loads((root/f'higher-projection-{seed}-{index}-{ex}.json').read_text());abc=expected['abc'];assert abc==[1,12*t+7,12*t*t+19*t+8]
    hd.fast_records=records;again=hd.project(abc,rr['integral']['classes'],ex);assert json.loads(json.dumps(again['marks']))==expected['marks'];assert all(x>0 and y*y==prod(1+a*x for a in abc) for x,y in expected['marks']);print(seed,index,t,r['upper'],r['integral']['integral_candidates'],len(expected['marks']),flush=True)
if __name__=='__main__':
    for i in map(int,sys.argv[2:]):check(int(sys.argv[1]),i,700)
