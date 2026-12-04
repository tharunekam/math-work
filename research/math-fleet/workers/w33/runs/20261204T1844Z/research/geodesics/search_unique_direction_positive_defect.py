"""Bounded positive-D search with strict uniqueness in every coordinate.

Only the actual cube edges are integral. Fractional strict-Hall witnesses
certify unique maximum-cardinality directional choices; actual C4/defect
and uniqueness are independently replayed before exporting an incumbent.
Solver timeouts are not exclusions.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import platform
import time
import numpy as np
import scipy
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def solve(n, seconds, objective):
    N, M = 1 << n, 1 << (n - 1)
    edges = [(v, i) for v in range(N) for i in range(n) if not v & (1 << i)]
    ei = {item: t for t, item in enumerate(edges)}

    def edge(v, i):
        return ei[(v & ~(1 << i), i)]

    faces = [(v, i, j) for i, j in combinations(range(n), 2) for v in range(N)
             if not v & ((1 << i) | (1 << j))]
    # Each face contributes two distinct link arcs, one per possible
    # direction being reoptimized; there is no integral link variable.
    base_flow = len(edges)
    base_empty = base_flow + 2 * len(faces)
    base_opp = base_empty + len(faces)
    count = base_opp + len(faces)
    lb = np.zeros(count)
    ub = np.ones(count)
    ub[base_flow:base_empty] = M
    integer = np.zeros(count)
    integer[:len(edges)] = 1
    rows, cols, vals, lo, hi = [], [], [], [], []

    def row(d, lower=-np.inf, upper=np.inf):
        k = len(lo)
        for j, c in d.items():
            if c:
                rows.append(k); cols.append(j); vals.append(c)
        lo.append(lower); hi.append(upper)

    inc = {t: [] for t in range(len(edges))}
    for idx, (v, i, j) in enumerate(faces):
        a, b = edge(v, i), edge(v ^ (1 << j), i)
        c, d = edge(v, j), edge(v ^ (1 << i), j)
        row({a:1,b:1,c:1,d:1}, upper=3)
        e0, e2 = base_empty + idx, base_opp + idx
        for e in (a,b,c,d):
            row({e0:1,e:1}, upper=1)
        row({e2:1,a:-1,b:-1,c:1,d:1}, lower=-1)
        row({e2:1,a:1,b:1,c:-1,d:-1}, lower=-1)
        for side, (u,w,p,q) in enumerate(((a,b,c,d),(c,d,a,b))):
            f = base_flow + 2*idx + side
            inc[u].append(f); inc[w].append(f)
            row({f:1,p:-M}, upper=0)
            row({f:1,q:-M}, upper=0)
            row({f:1,u:-M,w:-M}, upper=0)
    for e, fs in inc.items():
        coeff = {f:1 for f in fs}
        row({**coeff,e:M}, lower=M)
        row({**coeff,e:1}, upper=M)
    # Any positive-defect graph has an empty face; fix its translate and axes.
    for e in (edge(0,0),edge(0,1),edge(1,1),edge(2,0)):
        ub[e] = 0
    for i in range(n):
        row({t:1 for t,(_,j) in enumerate(edges) if i==j}, lower=M//2+1)
    row({**{base_empty+k:1 for k in range(len(faces))},
         **{base_opp+k:-1 for k in range(len(faces))}}, lower=1)
    mat = coo_matrix((np.array(vals,dtype=float),(rows,cols)),shape=(len(lo),count)).tocsc()
    cvec = np.zeros(count)
    if objective == 'max_edges':
        cvec[:len(edges)] = -1
    elif objective == 'min_edges':
        cvec[:len(edges)] = 1
    start = time.monotonic()
    ans = milp(cvec, integrality=integer, bounds=Bounds(lb,ub),
               constraints=LinearConstraint(mat,np.array(lo),np.array(hi)),
               options={'time_limit':seconds, 'mip_rel_gap':1.0})
    result = {'n':n,'dimension_sites':M,'only_binary_variables':len(edges),
              'continuous_variables':count-len(edges),'constraints':len(lo),
              'time_limit_seconds':seconds,'elapsed_monotonic_seconds':round(time.monotonic()-start,3),
              'objective':objective,'solver_status':int(ans.status),'solver_message':str(ans.message),
              'incumbent':ans.x is not None,'solver_only_exclusion_accepted':False}
    if ans.x is not None:
        take = set(np.flatnonzero(np.rint(ans.x[:len(edges)]).astype(int)))
        counts = [0]*5
        opp = 0
        for v,i,j in faces:
            x = [q in take for q in (edge(v,i), edge(v^(1<<j),i), edge(v,j), edge(v^(1<<i),j))]
            counts[sum(x)] += 1
            opp += sum(x)==2 and (x[0]==x[1])
        assert counts[4] == 0 and counts[0] > opp
        audits=[]
        for i in range(n):
            sites = [v for v in range(N) if not v & (1<<i)]
            S = {v for v in sites if edge(v,i) in take}; C=set(sites)-S
            neigh = {v:{u for u in S if (v^u).bit_count()==1 and
                edge(v,(v^u).bit_length()-1) in take and edge(v^(1<<i),(v^u).bit_length()-1) in take} for v in C}
            ratios=[]
            for size in range(1,len(C)+1):
                for sub in combinations(C,size):
                    hood=set.union(*(neigh[v] for v in sub))
                    assert len(hood)>size
                    ratios.append(Fraction(len(hood),size))
            audits.append({'direction':i,'chosen':len(S),'omitted':len(C),'subsets_replayed':len(ratios),
                           'minimum_strict_hall_ratio':str(min(ratios)) if ratios else None})
        result['independently_verified_witness']={'edges':[[v,v^(1<<i)] for t,(v,i) in enumerate(edges) if t in take],
            'face_edge_histogram':counts,'opposite_two':opp,'D':counts[0]-opp,'direction_audits':audits}
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=5);p.add_argument('--seconds',type=int,default=60)
    p.add_argument('--objective',choices=['feasible','max_edges','min_edges'],default='feasible');a=p.parse_args()
    out={'python_version':platform.python_version(),'scipy_version':scipy.__version__,
         'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
         'scope':'Bounded candidate search; only independently replayed incumbents are assertions.',
         'result':solve(a.n,a.seconds,a.objective)}
    print(json.dumps(out,indent=2))
