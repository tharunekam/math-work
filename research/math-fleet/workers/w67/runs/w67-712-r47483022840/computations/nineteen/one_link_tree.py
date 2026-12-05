"""Branch on link pairs and certify each upper bound by an integer subset cover."""
import argparse
import gzip
import itertools
import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

N = 18
SPACE = 1 << N
PAIRS = list(itertools.combinations(range(N), 2))
TRIPLES = list(itertools.combinations(range(N), 3))
PAIR = np.array([sum(1 << v for v in edge) for edge in PAIRS])
TRIPLE = np.array([sum(1 << v for v in edge) for edge in TRIPLES])
SIZE = np.array([x.bit_count() for x in range(SPACE)], dtype=np.int16)
EX = [0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486]
DEN = 1_000_000

def subset_sums(values):
    for i in range(N):
        width = 1 << i
        blocks = values.reshape(-1, 2*width)
        blocks[:, width:] += blocks[:, :width]
    return values

def catalogue(path):
    if path.suffix == '.gz':
        raw = gzip.decompress(path.read_bytes())
        assert len(raw) % 102 == 0
        return [int.from_bytes(raw[i:i+102], 'little') for i in range(0,len(raw),102)]
    return [int(record['old_mask']) for record in json.loads(path.read_bytes())['rows']]

def generate(base, target, cap18, node_limit, local_rule=None):
    old = np.zeros(SPACE,dtype=np.int16)
    old[TRIPLE] = [(base >> j) & 1 for j in range(len(TRIPLE))]
    edges = TRIPLE[old[TRIPLE] == 1].tolist()
    subset_sums(old)
    cap = np.array([EX[s+1] if s<17 else cap18 if s==17 else 32000 for s in SIZE],dtype=np.int16)
    rhs = cap-old
    if local_rule is not None: local_rule(base,N,rhs)
    pool = set(edges)
    pool.update(int(x) for x in np.flatnonzero((SIZE>=15)&(SIZE<=17)&(rhs <= (target * SIZE.astype(int)*(SIZE-1)//306)+1)))
    nodes = []
    start = time.monotonic()
    def dfs(ones, zeros):
        if len(nodes) >= node_limit: raise RuntimeError(f'node budget {node_limit}')
        here = len(nodes); nodes.append(None)
        chosen = len(ones)
        required = target-chosen
        available = sorted(set(range(len(PAIRS))).difference(ones,zeros))
        placed = np.zeros(SPACE,dtype=np.int16)
        placed[PAIR[ones]] = 1
        residual = rhs - subset_sums(placed)
        neg = np.flatnonzero(residual < 0)
        if len(neg):
            nodes[here] = {'overfull':int(neg[0])};return here
        if required > len(available):
            nodes[here] = {'remaining':True};return here
        if required <= 0: raise ValueError(('counterexample',ones))
        indices = sorted(pool)
        for iteration in range(65):
            A = (np.bitwise_and.outer(indices,PAIR[available]) == PAIR[available]).astype(np.float64)
            fit = linprog(-np.ones(len(available)),A_ub=csr_matrix(A),b_ub=residual[indices],bounds=(0,1),method='highs')
            del A
            if not fit.success: raise RuntimeError(fit.message)
            if -fit.fun < required - .00002:
                weights = [(int(k),math.ceil(max(0.,-v)*DEN)) for k,v in zip(indices,fit.ineqlin.marginals) if v < -1e-10]
                cover = [sum(w for k,w in weights if (k&int(PAIR[j])) == int(PAIR[j])) for j in available]
                cost = sum(w*int(residual[k]) for k,w in weights)+sum(max(0,DEN-x) for x in cover)
                if cost < DEN*required:
                    nodes[here] = {'dual':weights,'cost':cost};return here
            scores = np.zeros(SPACE);scores[PAIR[available]] = fit.x
            violation = subset_sums(scores)-residual
            bad = np.flatnonzero(violation > .000001)
            if len(bad):
                add = sorted(set(int(x) for x in bad[np.argsort(violation[bad])[-96:]])-set(indices))
                if not add:raise RuntimeError('constraint separation stalled')
                indices.extend(add);pool.update(add)
                continue
            fractional = [i for i,y in enumerate(fit.x) if .00001 < y < .99999]
            if not fractional:
                actual = ones+[available[i] for i,y in enumerate(fit.x) if y>.5]
                if len(actual)>=target: raise ValueError(('counterexample',actual[:target]))
                raise RuntimeError('could not recover rounded optimum')
            choice = min(fractional,key=lambda i: (abs(fit.x[i]-.5),i))
            p = available[choice]
            # The child constructs its own relaxation. Retaining parent matrices
            # and 2^18-point separation tables multiplies memory by tree depth.
            del fit, scores, violation, residual, placed, bad, indices
            left = dfs(ones,zeros+[p]);right = dfs(ones+[p],zeros)
            nodes[here]={'pair':p,'absent':left,'present':right};return here
        raise RuntimeError('separation budget')
    try:
        dfs([],[])
    except ValueError as e:
        if not e.args or not isinstance(e.args[0],tuple) or e.args[0][0]!='counterexample':raise
        return {'old':str(base),'target':target,'cap18':cap18,'link':e.args[0][1],'seconds':time.monotonic()-start}
    certificate={'old':str(base),'target':target,'cap18':cap18,'denominator':DEN,'nodes':nodes,'seconds':time.monotonic()-start}
    if local_rule is not None: certificate['local_table_sizes']=[4,5,6]
    return certificate

def main(local_rule=None):
    ap=argparse.ArgumentParser();ap.add_argument('catalogue',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--target',type=int,required=True);ap.add_argument('--cap18',type=int,required=True)
    ap.add_argument('--rows',nargs='+',type=int,required=True);ap.add_argument('--nodes',type=int,default=10000)
    a=ap.parse_args();a.output.mkdir(exist_ok=True);parents=catalogue(a.catalogue)
    for i in a.rows:
        f=a.output/f'case-{i:04d}.json.gz'
        if f.exists():continue
        cert=generate(parents[i],a.target,a.cap18,a.nodes,local_rule);cert['row']=i
        raw=json.dumps(cert,separators=(',',':')).encode();tmp=f.with_suffix('.tmp');tmp.write_bytes(gzip.compress(raw,mtime=0));tmp.replace(f)
        print(json.dumps({'row':i,'nodes':len(cert.get('nodes',[])),'solution':cert.get('link'),'seconds':cert['seconds'],'bytes':f.stat().st_size}),flush=True)

if __name__=='__main__':main()
