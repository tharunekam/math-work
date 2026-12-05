"""Search and verify integer scan weights obstructing a mixed-orientation oblong packing.

A label k contributes k+1 occurrences of span k and k occurrences of span k+1
over all rows and columns of a full square. Any assignment of weights with
nonpositive score on every legal scan must therefore give nonpositive total
weight to this inventory. Certification uses integer arithmetic only.
"""
from functools import reduce
from math import gcd

def target(labels):
    return [value for k in labels for value in (k+1,k)]

def max_scan(side,labels,weights):
    scores = [None]*(side+1)
    scores[0] = 0
    for i,k in enumerate(labels):
        prev = scores[:]
        for direction in (0,1):
            length = k+direction
            weight = weights[2*i+direction]
            for s in range(length,side+1):
                small = prev[s-length]
                if small is None:
                    continue
                value = small+weight
                if scores[s] is None or scores[s]<value:
                    scores[s]=value
    return scores[side]

def verifies(side,labels,weights):
    if len(weights)!=2*len(labels) or not all(type(v) is int for v in weights):
        return False
    score = max_scan(side,labels,weights)
    return (score is None or score<=0) and sum(x*y for x,y in zip(target(labels),weights))>0

def frontier(side,labels,weights,order):
    # Each entry stores the score and a mask of the chosen label/projection pairs.
    scores = [[(float('-inf'),0)]*(side+1)]
    scores[0][0] = (0.,0)
    for i in order:
        old=scores[-1]
        new=old.copy()
        for j,length in ((2*i,labels[i]),(2*i+1,labels[i]+1)):
            bit=1<<j
            for width in range(length,side+1):
                previous, choices=old[width-length]
                value=previous+weights[j]
                if value>new[width][0]:
                    new[width]=(value,choices|bit)
        scores.append(new)
    return scores

def violating_scans(side,labels,weights):
    n=len(labels)
    prefix=frontier(side,labels,weights,range(n))
    suffix=frontier(side,labels,weights,reversed(range(n)))[::-1]
    found=set()
    for i,k in enumerate(labels):
        for j in (0,1):
            rem=side-k-j
            if rem<0: continue
            left=prefix[i]; right=suffix[i+1]; bit=1<<(2*i+j)
            score,mask=max((left[s][0]+right[rem-s][0]+weights[2*i+j],
                            left[s][1]|right[rem-s][1]|bit) for s in range(rem+1))
            if score>1.0e-7: found.add(mask)
    return found

def repair_certificate(side,labels,weights):
    for scale in (1,2,3,4,6,12,24,60,120,1000,1000000):
        integers=[int(round(scale*x)) for x in weights]
        largest=max_scan(side,labels,integers)
        if largest is not None and largest>0:
            integers=[x-largest for x in integers]
        divisor=reduce(gcd,integers,0)
        if divisor: integers=[x//divisor for x in integers]
        if verifies(side,labels,integers): return integers
    return None

def separate(side,labels,max_rounds=100):
    from scipy.optimize import linprog
    import numpy as np
    b=np.array(target(labels),dtype=float)
    patterns=set()
    for round_id in range(1,max_rounds+1):
        masks=sorted(patterns)
        matrix=np.array([[int((m>>j)&1) for j in range(b.size)] for m in masks])
        lp=linprog(-b,A_ub=matrix if masks else None,b_ub=np.zeros(len(masks)) if masks else None,
                   bounds=(-1,1),method='highs')
        if not lp.success: raise RuntimeError(lp.message)
        if -lp.fun<1.0e-7:
            return {"status":"no_separator_found","rounds":round_id,"patterns":len(masks)}
        weights=lp.x.tolist()
        added=violating_scans(side,labels,weights)-patterns
        if not added:
            cert=repair_certificate(side,labels,weights)
            if cert is None: return {"status":"uncertified","rounds":round_id}
            return {"status":"impossible","rounds":round_id,"patterns":len(masks),"weights":cert}
        patterns.update(added)
    return {"status":"round_limit","rounds":max_rounds,"patterns":len(patterns)}

if __name__ == "__main__":
    import argparse
    import json
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("side", type=int)
    arg.add_argument("labels", metavar="k", nargs="+", type=int)
    args = arg.parse_args()
    if args.side<=0 or any(k<=0 for k in args.labels) or len(set(args.labels))!=len(args.labels):
        arg.error("A board has positive side and distinct positive labels")
    labels = sorted(args.labels)
    if sum(k*(k+1) for k in labels) != args.side**2:
        arg.error("The tile area must equal the board area")
    result = separate(args.side,labels)
    if result["status"] == "impossible":
        assert verifies(args.side,labels,result["weights"])
    print(json.dumps({"side":args.side,"labels":labels,**result}))
