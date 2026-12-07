"""Build or verify a finite Hall certificate for 111 slots and the primes through 59.

The certificate stores the exact nontrivial successor states, with stage
and target implicit in the nesting. A packed integer stores 5 low bits of
remaining row count and a nonnegative neighbor bitmask above them.
"""
import argparse
import hashlib
import json
from pathlib import Path

WIDTH = 111
PRIMES = [p for p in range(2,60) if all(p % d for d in range(2,int(p**0.5)+1))]
GOALS = list(range(len(PRIMES)+1))

def phase_columns():
    return [[sum(1 << y for y in range(WIDTH) if (r+y)%p==0)
             for r in range(p)] for p in PRIMES]

def pack(need,used):
    return (used<<5)|need

def children(target,left,cell,columns):
    need,used=cell&31,cell>>5
    if used.bit_count()>=target or need>left+1:
        return
    if need==0:
        raise ValueError("Completed deficient choice")
    yield need,used
    for phase in columns:
        yield need-1,used|phase

def mandatory(target,left,need,used):
    return used.bit_count()<target and need<=left

def build():
    all_layers=[]
    columns=phase_columns()
    for target in GOALS:
        front={pack(target,0)}
        layers=[]
        for stage,phases in enumerate(columns):
            left=len(PRIMES)-stage-1
            following={pack(need,used) for node in front
                       for need,used in children(target,left,node,phases)
                       if mandatory(target,left,need,used)}
            layers.append([format(x,'x') for x in sorted(following)])
            front=following
        all_layers.append(layers)
    return {"width":WIDTH,"primes":PRIMES,"encoding":"hex((used<<5)|need)","layers":all_layers}

def verify(certificate):
    if certificate['width']!=WIDTH or certificate['primes']!=PRIMES:
        raise ValueError("Wrong arithmetic problem")
    layers_by_goal=certificate['layers']
    if len(layers_by_goal)!=len(GOALS):
        raise ValueError("Missing a Hall cardinality")
    columns=phase_columns()
    stats=[]
    for target,layers in enumerate(layers_by_goal):
        if len(layers)!=len(PRIMES):
            raise ValueError("Missing a prime stage")
        front={pack(target,0)}
        nodes=checked=discharged=listed=0
        peak=len(front)
        for stage,(phases,encoded) in enumerate(zip(columns,layers)):
            left=len(PRIMES)-stage-1
            nxt={int(entry,16) for entry in encoded}
            if any(x<0 or x>>5>=1<<WIDTH or x&31>len(PRIMES) for x in nxt):
                raise ValueError("Cell outside the declared slots or row range")
            peak=max(peak,len(nxt))
            for node in front:
                nodes+=1
                for need,used in children(target,left,node,phases):
                    checked+=1
                    if not mandatory(target,left,need,used):
                        discharged+=1
                    elif pack(need,used) in nxt:
                        listed+=1
                    else:
                        raise ValueError(("Uncovered phase choice",target,stage,node,need,used))
            front=nxt
        for node in front:
            need,used=node&31,node>>5
            if need==0 and used.bit_count()<target:
                raise ValueError("Deficient terminal state")
        stats.append(dict(target=target,expanded_cells=nodes,checked_successors=checked,
                          cutoff_successors=discharged,listed_successors=listed,peak_layer=peak))
    return {"width":WIDTH,"prime_count":len(PRIMES),"targets":len(GOALS),
            "expanded_cells":sum(x['expanded_cells'] for x in stats),
            "checked_successors":sum(x['checked_successors'] for x in stats),
            "peak_layer":max(x['peak_layer'] for x in stats),"per_target":stats}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=('build','verify'))
    parser.add_argument('certificate',type=Path)
    args=parser.parse_args()
    if args.mode=='build':
        data=build()
        args.certificate.write_text(json.dumps(data,separators=(',',':'))+'\n')
    else:
        data=json.loads(args.certificate.read_text())
    result=verify(data)
    result['certificate_sha256']=hashlib.sha256(args.certificate.read_bytes()).hexdigest()
    print(json.dumps(result,indent=2))
