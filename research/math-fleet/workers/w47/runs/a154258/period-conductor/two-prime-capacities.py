"""Upper-bound two-prime fibre coverage, allowing all feasible allocations."""
import argparse, json
from itertools import combinations
from pathlib import Path


def exclusive_caps(layer, sign, n):
    values=[]
    for cap,count in layer[sign]['exceptional_capacities'].items():
        values.extend([int(cap)]*count)
    return (sorted(values,reverse=True)+[4]*n)[:n]


def pair_bounds(q,a,r,b,k):
    qa=a['uniform_minimum']; rb=b['uniform_minimum']
    if max(qa,rb)>k:return None
    best=0;config=None
    for sign in ('-5','5'):
        cq=exclusive_caps(a,sign,k);cr=exclusive_caps(b,sign,k)
        for x in range(k-rb+1):
            for y in range(min(k-x,k-qa)+1):
                h=k-x-y
                cap=sum(cq[:x])*r*r+sum(cr[:y])*q*q+2*q*r*h
                if cap>best:
                    best=cap;config=(sign,x,y,h)
    return {'capacity':best,'grid':(q*r)**2,'maximising_relaxation':config,'excluded':best<(q*r)**2}


def analyze(data, ceiling):
    results={}
    for a,b in combinations(data,2):
        q,r=a['q'],b['q']; entries={}
        for e,x in a['layers'].items():
            for f,y in b['layers'].items():
                threshold=None;examples={}
                for k in range(1,ceiling+1):
                    ans=pair_bounds(q,x,r,y,k)
                    if ans is not None and k in (25,26,27,28,29,30):examples[k]=ans
                    if ans is not None and not ans['excluded']:
                        threshold=k
                        break
                entries[f'{e},{f}']={'first_k_permitting_the_pair_in_this_relaxation':threshold,'examples':examples}
        results[f'{q},{r}']=entries
    return results


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--ceiling',type=int,default=100)
    a=ap.parse_args()
    r=analyze(json.loads(a.input.read_text()),a.ceiling)
    a.output.write_text(json.dumps(r,indent=2)+'\n')
    for pair,entries in r.items():print(pair,[(e,row['first_k_permitting_the_pair_in_this_relaxation']) for e,row in entries.items()])
