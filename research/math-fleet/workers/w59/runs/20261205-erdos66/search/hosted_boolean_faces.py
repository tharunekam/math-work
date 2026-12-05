"""Integer search on selected Boolean coordinates above half a finite horizon.

The finite equations on such a face are linear. The mixed-integer optimizer
only suggests point sets. Publication always invokes both independent exact
finite-certificate checkers.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import random
import tempfile
import time
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix, hstack

import packed_check
import search


def counts(points, horizon):
    result = [0] * horizon
    ordered = sorted(points)
    for i, x in enumerate(ordered):
        if 2*x >= horizon:
            break
        result[2*x] += 1
        for j in range(i+1, len(ordered)):
            n = x + ordered[j]
            if n >= horizon:
                break
            result[n] += 2
    return result


def population(source):
    reference = source / "intermediate/horizon-4382.json"
    mixture = json.loads((source / "relaxations/horizon-4383-rational-mixture.json").read_text())
    if sha256(reference.read_bytes()).hexdigest() != mixture["reference"]["sha256"]:
        raise ValueError("mixture donor hash mismatch")
    donor = set(json.loads(reference.read_text())["elements"])
    return [tuple(sorted((donor-set(v["remove"]))|set(v["add"]))) for v in mixture["members"]]


def discrepancy(points, horizon):
    rows = counts(points, horizon)
    return {n: max(lo-rows[n], rows[n]-hi) for n in range(64,horizon)
            for lo,hi in [search.interval(n)] if not lo <= rows[n] <= hi}


def equations(points, variables, horizon):
    if not variables or 2*variables[0] < horizon:
        raise ValueError("two variable coordinates can contribute on a row")
    fixed = set(points).difference(variables)
    base = counts(fixed, horizon)
    row, col = [], []
    for j,x in enumerate(variables):
        for y in fixed:
            n = x+y
            if 64 <= n < horizon:
                row.append(n-64)
                col.append(j)
    M = coo_matrix((np.ones(len(row)),(row,col)),shape=(horizon-64,len(variables))).tocsc()
    low, high = [], []
    for n in range(64,horizon):
        lo,hi = search.interval(n)
        low.append((lo-base[n]+1)//2)
        high.append((hi-base[n])//2)
    return fixed, M, np.array(low), np.array(high)


def audit_family(bank):
    common = set.intersection(*(set(p) for p in bank))
    variable = sorted(set.union(*(set(p) for p in bank))-common)
    _,M,lower,upper = equations(bank[0],variable,4383)
    for points in bank:
        included = set(points)
        totals = M @ np.array([x in included for x in variable],dtype=int)
        errors = set(np.flatnonzero((totals<lower)|(totals>upper))+64)
        if errors != set(discrepancy(included,4383)):
            raise ValueError("linear model disagrees with direct ordered-pair counts")
    return variable


def attempt(trial):
    center, donor2, common_face, horizon, seed, duration = trial
    rng = random.Random(seed)
    center, donor2 = set(center), set(donor2)
    bad = discrepancy(center,horizon)
    if not bad:
        return sorted(center)
    floor = max((horizon+1)//2, min(bad)-rng.choice((80,200,400,600,900)))
    floor = min(floor, min(bad))
    if floor*2 < horizon:
        return None
    pool = list(range(floor,horizon))
    priority = {x for r in bad for y in center if floor <= (x:=r-y) < horizon}
    # Imported mixture coordinates, disagreements between parents, and points
    # capable of repairing a currently failing row receive independent attention.
    support = {x for x in common_face if floor<=x<horizon}
    support.update(x for x in center^donor2 if floor<=x<horizon)
    support.update(rng.sample(sorted(priority), min(len(priority),rng.choice((6,16,40,80)))))
    support.update(rng.sample(pool,min(len(pool),rng.choice((25,50,90,160,240,len(pool))))))
    variables = sorted(support)
    fixed, M, low, high = equations(center,variables,horizon)
    old = np.array([x in center for x in variables],dtype=float)
    actual = M @ old
    # Some trials may transfer a defect to a tight row, which permits a route
    # between single-defect donors. Only zero-error integer sets are published.
    active = list(np.flatnonzero((low>actual)|(high<actual)))
    weights = [rng.randint(3,9) for _ in active]
    sign = [1 if actual[i]<low[i] else -1 for i in active]
    capacity = [max(low[i]-actual[i],actual[i]-high[i]) for i in active]
    if rng.random()<.6:
        adjustable = np.asarray(M.sum(axis=1)).ravel()>0
        tight = list(np.flatnonzero(adjustable & ((actual==low)|(actual==high))))
        for i in rng.sample(tight,min(len(tight),rng.choice((4,12,30,60)))):
            active.append(i)
            sign.append(1 if actual[i]==low[i] else -1)
            capacity.append(1)
            weights.append(rng.randint(1,5))
    slack = coo_matrix((sign,(active,np.arange(len(active)))),shape=(len(low),len(active))).tocsc()
    matrix = hstack([M,slack],format="csc")
    nvars = len(variables)+len(active)
    # The linear perturbation is too small to add even one unit of weighted error.
    perturb = np.array([rng.uniform(-.12,.12)/len(variables) for _ in variables])
    objective = np.r_[perturb, np.array(weights,dtype=float)]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",RuntimeWarning)
        result = milp(objective,integrality=np.ones(nvars),
                      bounds=Bounds(np.zeros(nvars),np.r_[np.ones(len(variables)),capacity]),
                      constraints=LinearConstraint(matrix,low,high),
                      options={"time_limit":float(duration),"threads":1,"random_seed":seed,
                               "mip_rel_gap":0.0})
    if result.x is None or np.max(np.abs(result.x-np.rint(result.x)))>1e-6:
        return None
    return sorted(fixed|{x for x,b in zip(variables,result.x) if b>.5})


def run(args):
    import experiment
    from hosted_lp_refits import payload_bytes
    source = Path(__file__).resolve().parent
    initial = population(source)
    common = audit_family(initial)
    if len(common)!=98:
        raise ValueError("unexpected mixture-variable count")
    print("All nine individual count vectors agree with the exact restricted equations.",flush=True)
    rng = random.Random(args.seed)
    end = time.monotonic()+args.seconds
    refresh = 0
    global_h = 0
    runs = 0
    bank = {}
    with ProcessPoolExecutor(max_workers=args.jobs) as workers, tempfile.TemporaryDirectory(dir=experiment.work) as tmp:
        while time.monotonic()+2 < end:
            if time.monotonic()>=refresh:
                experiment.refresh()
                h,record = search.read(experiment.best_global(),dyadic=False)
                if h >= args.target:
                    break
                if h>global_h:
                    global_h=h
                    eligible = [tuple(record)]+[s for s in initial if h<=4400]
                    bank = {s: sum(discrepancy(s,h+1).values()) for s in eligible}
                refresh=time.monotonic()+90
            known=list(bank)
            trials=[]
            for _ in range(args.jobs):
                parent=rng.choices(known,weights=[1/(1+bank[s])**1.5 for s in known])[0]
                trials.append((parent,rng.choice(known),common,global_h+1,rng.randrange(1,2**30),
                               max(1,min(end-time.monotonic(),rng.choice((4,7,12,18,26))))))
            for candidate in workers.map(attempt,trials):
                runs+=1
                if candidate is None:
                    continue
                s=tuple(candidate)
                bad=discrepancy(s,global_h+1)
                if bad:
                    score=sum(bad.values())
                    if score > max(12,2*min(bank.values())):
                        continue
                    bank[s]=score
                    if len(bank)>80:
                        keep=rng.sample(list(bank),20)
                        keep.extend(sorted(bank,key=bank.get)[:45])
                        bank={t:bank[t] for t in keep}
                    continue
                pts=set(s)
                horizon=global_h+1
                while horizon<args.target:
                    lo,hi=search.interval(horizon)
                    if not lo<=sum(horizon-x in pts for x in pts)<=hi:
                        break
                    horizon+=1
                out=Path(tmp)/f"horizon-{horizon}.json"
                out.write_bytes(payload_bytes(horizon,s))
                search.read(out,dyadic=False)
                packed_check.verify(out)
                experiment.publish_improvements(out,None,force=True)
                print(f"Exact improvement H{horizon}, seed batch {runs}, SHA256 {sha256(out.read_bytes()).hexdigest()}",flush=True)
                refresh=0
                break
            if runs%40==0:
                print(f"{runs} integer optimization trials; current H{global_h}; minimum remaining row error {min(bank.values())}.",flush=True)
    experiment.refresh()
    print(f"Largest independently checked horizon {experiment.horizon(experiment.best_global())}; {runs} trials.",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds",type=int,required=True)
    parser.add_argument("--seed",type=int,required=True)
    parser.add_argument("--jobs",type=int,default=2)
    parser.add_argument("--target",type=int,default=8192)
    args=parser.parse_args()
    if min(args.seconds,args.jobs)<1 or args.target<=4382:
        parser.error("invalid research budget or target")
    run(args)
