"""Generate integral infeasibility certificates. HiGHS supplies candidates; the output has a direct exact verifier."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent
CASES = json.loads((HERE / "lower.json").read_text())
def capacities(sites, allowed):
    result = {}
    for p, residues in allowed.items():
        groups = defaultdict(list)
        for i, site in enumerate(sites):
            if site % p in residues:
                groups[site % p].append(i)
        result[p] = dict(groups)
    return result

def margin(groups, weights):
    return sum(weights) - sum(max((sum(weights[i] for i in group) for group in classes.values()), default=0)
                              for classes in groups.values())

def find_tree(sites, allowed):
    groups = capacities(sites, allowed)
    ones = [1] * len(sites)
    if margin(groups, ones) > 0:
        return ones
    columns = [(p, r, ix) for p, classes in groups.items() for r, ix in classes.items()]
    labels = list(allowed)
    number = len(sites)
    rows, cols, values = [], [], []
    for j, (p, r, ix) in enumerate(columns):
        rows.append(number + labels.index(p)); cols.append(j); values.append(1)
        for i in ix:
            rows.append(i); cols.append(j); values.append(-1)
    for i in range(number):
        rows.append(i); cols.append(len(columns)); values.append(1)
    A = coo_matrix((values, (rows, cols)), shape=(number+len(labels),len(columns)+1)).tocsr()
    lp = linprog([0] * len(columns) + [-1], A_ub=A, b_ub=[0]*number + [1]*len(labels),method="highs")
    assert lp.success,lp.message
    weights = np.maximum(0,-lp.ineqlin.marginals[:number])
    if -lp.fun < 1 - 1e-8:
        positive = weights[weights > 1e-8]
        assert len(positive)
        weights /= min(positive)
        for scale in [1,2,3,4,5,6,8,12,20,40,100,500,5000,50000,1000000]:
            witness = np.rint(weights*scale).astype(int).tolist()
            if margin(groups, witness)>0:
                g=gcd(*witness)
                return [n//g for n in witness]
    alternatives = [(min(v, 1-v) * (len(ix)-1),len(ix),p,r) for (p,r,ix),v in zip(columns,lp.x)
                    if 1e-8 < v < 1-1e-8 and len(ix)>1]
    if not alternatives:
        alternatives=[(0,len(ix),p,r) for p,r,ix in columns if len(ix)>1]
    if not alternatives:
        raise ValueError("No branching class to separate the remaining site weights")
    _,_,p,r=max(alternatives)
    yes = {q:t for q,t in allowed.items() if q!=p}
    no = dict(allowed)
    no[p] = allowed[p] - {r}
    return {"p":p,"r":r,"on":find_tree([x for x in sites if x%p!=r],yes),"off":find_tree(sites,no)}

def reflect(tree, half):
    if isinstance(tree,list):
        return list(reversed(tree))
    p = tree["p"]
    return {"p":p,"r":(half+1-tree["r"])%p,
            "on":reflect(tree["on"],half),"off":reflect(tree["off"],half)}

def main(p):
    case=CASES[str(p)]
    primes=case["odd_primes"]
    half=(case["width"]+1)//2
    result={}
    for residues in product(range(3),range(5),range(7)):
        key="".join(map(str,residues))
        if key in result: continue
        sites=[i for i in range(1,half+1) if all(i%q!=r for q,r in zip(primes,residues))]
        result[key]=find_tree(sites,{q:set(range(q)) for q in primes[3:]})
        reverse="".join(str((half+1-r)%q) for q,r in zip(primes,residues))
        if reverse!=key: result[reverse]=reflect(result[key],half)
        print(p,key,len(result),flush=True)
    assert len(result)==105
    (HERE/f"weights-{p}.json").write_text(json.dumps(result,separators=(",",":"),sort_keys=True)+"\n")
if __name__=="__main__":
    main(int(sys.argv[1]))
