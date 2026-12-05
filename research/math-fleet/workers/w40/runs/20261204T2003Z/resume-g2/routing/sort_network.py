"""Build a clause-routing network in wide integer operations starting from only its variable labels."""
from itertools import groupby
from routing import bitmask,permute,Circuit

def regular(width,step):
    """Even-lane mask of lower ports in stride-separated pairs."""
    pairs=width//2
    return bitmask(width,(2*i for i in range(pairs) if not i&step))

def build_sort(circuit):
    slots=[x for c in circuit.clauses for x in (c+[0]*4)[:4]]
    slots += [0]*(circuit.n-len(slots))
    labels=[abs(l) for l in slots]
    original=list(labels)
    N=circuit.n;W=2*N;keys=max(labels).bit_length()
    bits=[bitmask(W,(2*i for i,x in enumerate(labels) if x>>b&1)) for b in range(keys)]
    first=list(bits);full=bitmask(W,range(0,W,2))
    regulars=[regular(W,1<<j) for j in range(N.bit_length()-1)]+[full]
    stages=[]
    for k in range(1,N.bit_length()):
        asc=regulars[k]
        for j in reversed(range(k)):
            d=2<<j;lo=regulars[j]
            gt=lt=0
            for b in bits:
                x=b&lo;y=(b>>d)&lo
                ne=x^y
                gt=(gt&(lo^ne))|(x&ne)
                lt=(lt&(lo^ne))|(y&ne)
            ctrl=(gt&asc)|(lt&(full^asc))
            stage=(d,ctrl|(ctrl<<1));stages.append(stage)
            bits=[permute(v,[stage]) for v in bits]
    check=[sum(((v>>(2*i))&1)<<j for j,v in enumerate(bits)) for i in range(N)]
    assert check==sorted(labels)
    groups={key:[i for i,_ in g] for key,g in groupby(enumerate(check),key=lambda t:t[1])}
    circuit.ranges={k:(ls[0],ls[-1]+1) for k,ls in groups.items() if k}
    circuit.sw=stages;circuit.spread=[]
    for j in range(max(len(v) for k,v in groups.items() if k).bit_length()):
        s=2<<j
        mask=full & (full<<s)
        for b in bits:mask &= ~(b^(b<<s))
        circuit.spread.append((s,mask|(mask<<1)))
    return first,regulars,keys
