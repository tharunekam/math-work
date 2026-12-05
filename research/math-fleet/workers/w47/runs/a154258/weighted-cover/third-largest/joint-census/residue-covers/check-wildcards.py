"""Exhaust all residue selections, allowing the stated number of arbitrary exceptions."""
from argparse import ArgumentParser
from pathlib import Path
import json
import numpy as np


def fibonacci(n):
    a,b = 0,1
    for _ in range(n):
        a,b = b,a+b
    return a


def compressed_column(values, prime):
    residues = [x % prime for x in values]
    labels = {r:i for i,r in enumerate(sorted(set(residues)))}
    return np.array([labels[r] for r in residues],dtype=np.int32)


def exclude(columns, n, wildcards):
    counts = {'nodes':0, 'root_cuts':0, 'cuts':0, 'max_depth':0}

    def search(active, available, depth):
        counts['nodes'] += 1
        counts['max_depth'] = max(depth,counts['max_depth'])
        if len(active) <= wildcards:
            return True
        if not available:
            return False
        weights = np.full(len(active),256,dtype=np.int64)
        for iteration in range(20):
            total = int(weights.sum())
            load = np.zeros(len(active),dtype=np.int32)
            bound = 0
            if wildcards:
                free = np.argpartition(weights,len(weights)-wildcards)[-wildcards:]
                bound += int(weights[free].sum())
                load[free] += 1
            best = -1
            for i,column in enumerate(available):
                labels = column[active]
                # Exact integer accumulator, including multiplicities.
                hist = np.zeros(int(labels.max())+1,dtype=np.int64)
                np.add.at(hist,labels,weights)
                chosen = int(hist.argmax())
                peak = int(hist[chosen])
                bound += peak
                load += labels == chosen
                if peak > best:
                    best,pivot,pivot_hist,pivot_labels = peak,i,hist,labels
            if bound < total:
                counts['cuts'] += 1
                counts['root_cuts'] += int(depth==0)
                return False
            if iteration == 19 or (iteration==0 and bound>2*total):
                break
            weights = np.where(load==0,np.minimum(4096,weights+np.maximum(1,weights//4)),
                      np.where(load>1,np.maximum(4,weights*4//(3+load)),weights))
        # Any pivot class ultimately selected must make up the deficit left by all
        # other column maxima and by the arbitrary positions.
        needed = max(1,total-(bound-best))
        candidates = sorted(np.flatnonzero(pivot_hist>=needed),key=lambda v:(-pivot_hist[v],v))
        rest = available[:pivot]+available[pivot+1:]
        return any(search(active[pivot_labels!=v],rest,depth+1) for v in candidates)

    feasible = search(np.arange(n),columns,0)
    return feasible,counts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    args = parser.parse_args()
    cases = json.loads((args.directory/'cases.json').read_text())
    results = []
    for parity in [0,1]:
        p = json.loads((args.directory/f'points-{parity}.json').read_text())
        vals = [fibonacci(s)+fibonacci(t)**2 for s,t in p['points']]
        assert len(vals)==len(set(vals))==p['N'] and len(vals)<1000000
        columns = {}
        for m,case in sorted(cases.items(),key=lambda x:-x[1]['quota']):
            primes = case['ps']
            assert len(primes)==len(set(primes)) and all(q>2 for q in primes)
            for q in primes:
                if q not in columns:
                    columns[q] = compressed_column(vals,q)
            feasible,counts = exclude([columns[q] for q in primes],len(vals),case['quota'])
            row = dict(M=int(m),parity=parity,samples=len(vals),wildcards=case['quota'],
                       primes=len(primes),feasible=feasible,**counts)
            print(json.dumps(row),flush=True)
            results.append(row)
    (args.directory/'exclusion.json').write_text(json.dumps(results,indent=2)+'\n')
    assert all(row['feasible'] is False for row in results)


if __name__=='__main__':
    main()
