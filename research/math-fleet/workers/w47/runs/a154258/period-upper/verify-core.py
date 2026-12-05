"""Independent finite exclusion test for the core left by an audited period deletion."""
import argparse
import json
from pathlib import Path
import numpy as np


def pair_sample(n, parity, seed):
    def advance(x):
        x ^= (x << 13) & 0xffffffff
        x ^= x >> 17
        return (x ^ (x << 5)) & 0xffffffff

    pairs = []
    seen = set()
    x = seed
    while len(pairs) < n:
        x = advance(x)
        s = x + 2
        x = advance(x)
        t = x + 2
        u, v = s % 3 != 0, t % 3 != 0
        if (u or v) and (u+v) % 2 != parity and (s,t) not in seen:
            seen.add((s,t))
            pairs.append((s,t))
    return np.asarray(pairs, dtype=np.int64).T


def residue_labels(prime, period, s, t):
    x, y = 0, 1
    fib = []
    for _ in range(period):
        fib.append(x)
        x, y = y, (x+y) % prime
    assert (x,y) == (0,1)
    squares = [(v*v) % prime for v in fib]
    # Python integer arithmetic also handles primes far above the 32-bit range.
    residues = [(fib[i]+squares[j]) % prime for i,j in zip(s % period, t % period)]
    labels = {value: i for i,value in enumerate(sorted(set(residues)))}
    return np.array([labels[v] for v in residues],dtype=np.int32), len(labels)


def exclude(columns, n, max_nodes):
    counts = dict(nodes=0, cuts=0, max_depth=0)
    def visit(indices, remaining):
        counts["nodes"] += 1
        counts["max_depth"] = max(counts["max_depth"],len(columns)-len(remaining))
        if counts["nodes"] > max_nodes:
            raise RuntimeError("node budget exhausted")
        if len(indices)==0:
            raise ValueError("a covering assignment survived")
        if not remaining:
            return
        weights = np.full(len(indices),256,dtype=np.int64)
        # Every bound is valid for ANY nonnegative choice of the integral weights.
        # Updating them only affects how quickly an empty subtree is certified.
        selected = [(j, columns[j][0][indices], columns[j][1]) for j in remaining]
        for round_no in range(18):
            histograms = {}
            used = np.zeros(len(indices),dtype=np.int16)
            for j, labels, width in selected:
                # bincount accumulates in binary64. All addends are integers and any
                # partial sum is at most 4096*n < 2^53, hence it is exact.
                hist = np.bincount(labels,weights=weights,minlength=width).astype(np.int64)
                best = int(hist.argmax())
                histograms[j] = (hist,int(hist[best]))
                used += labels==best
            cap = sum(v[1] for v in histograms.values())
            total = int(weights.sum())
            if cap < total:
                counts["cuts"] += 1
                return
            if round_no==17 or (round_no==0 and cap>2*total):
                break
            weights = np.where(used==0,np.minimum(4096,weights+np.maximum(1,weights//4)),
                               np.where(used>1,np.maximum(4,(4*weights)//(3+used)),weights))
        pivot = max(remaining,key=lambda j:histograms[j][1])
        hist,peak = histograms[pivot]
        needed = total-(cap-peak)
        rest = [j for j in remaining if j!=pivot]
        labels = columns[pivot][0][indices]
        # When the other primes' total capacity already reaches total, a
        # zero-hit residue also can be pruned: replacing it by any positive-hit
        # residue only enlarges a cover while preserving all other assignments.
        for value in np.flatnonzero(hist>=max(1,needed)):
            visit(indices[labels!=value],rest)
    visit(np.arange(n),list(range(len(columns))))
    return counts


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("receipt",type=Path)
    p.add_argument("--limit",type=int,default=30000)
    args=p.parse_args()
    r=json.loads(args.receipt.read_text())
    table=json.loads((args.receipt.parent/r["table"]).read_text())
    periods={int(prime):t for prime,t in table["periods"]}
    core=list(map(int,r["core"]))
    n,parity,seed=r["samples"],r["parity"],r["seed"]
    assert 0<n<=200000 and parity in (0,1) and 0<seed<2**32
    s,t=pair_sample(n,parity,seed)
    columns=[residue_labels(q,periods[q],s,t) for q in core]
    result=exclude(columns,n,args.limit)
    print(json.dumps(dict(period_upper=r["period_upper"],parity=parity,samples=n,seed=seed,
                          core=len(core),feasible=False,**result)))


if __name__=="__main__":
    main()
