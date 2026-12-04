"""All-pole row MILP for the existing fixed MO316208 mixed upper motif.

Every per-pole row is enumerated with exact integer arithmetic. MILP only
finds candidates; its infeasibility/timeout is not a formal exclusion receipt.
Every proposed solution is replayed by the independent exact checker.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'triage-upper'))
sys.path.insert(0, str(ROOT))
from branch_support import rows
from port_filter import fixed, fronts, valid, M
from cap_replay_review import replay
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_array

DESIRED = {('s', 2): ('e', 0), ('s', 4): ('e', 1),
           ('s', 10): ('e', 10), ('s', 11): ('e', 11),
           ('s', 12): ('e', 4), ('s', 13): ('e', 12)}


def build(C, shift, sink):
    slots, front = fronts(C)
    motif = fixed(shift)
    assert shift % 2 == sink % 2 == C % 2
    assert all((not isinstance(a, int) or a in slots[0]) and
               (not isinstance(b, int) or b in slots[1]) for a, b in motif)
    assert sink in slots[0] - set(dict(motif))
    graph = front | dict(motif) | {sink: ('e', 0)}
    assert valid(graph, DESIRED)
    # Confirm that merging the dictionaries did not lose a forced edge.
    assert len(graph) == len(front) + len(motif) + 1
    assert len(set(graph.values())) == len(graph)
    outs = slots[0] - set(dict(motif)) - {sink}
    ins = slots[1] - {b for a, b in motif}
    assert len(outs) == len(ins)
    grouped = defaultdict(list)
    for a in sorted(outs):
        for b in sorted(ins):
            if a != b and valid(graph | {a: b}, DESIRED):
                grouped[a+b].append((a,b))
    tables = {S: rows(es, graph, DESIRED) for S, es in sorted(grouped.items())}
    # Rows are zero-charge HH sets at one pole, not small template packets.
    variants = [(S, row) for S, alts in tables.items() for row in alts if row]
    # Contract compulsory chains. A remaining HH arc joins the free output
    # of one chain to the free input of another; a zero-length chain is kept.
    nodes = set(graph) | set(graph.values()) | outs | ins
    parent = {v: v for v in nodes}
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for a,b in graph.items():
        parent[find(a)] = find(b)
    roots = sorted({find(v) for v in nodes}, key=repr)
    idx = {r: i for i,r in enumerate(roots)}
    component = {v: idx[find(v)] for v in nodes}
    colors = {}
    for color,(start,end) in enumerate(DESIRED.items()):
        for v in [start,end]:
            k = component[v]
            assert k not in colors or colors[k] == color
            colors[k] = color
    nv, nc = len(variants), len(roots)
    color_idx = lambda v: nv + component[v]
    rank_idx = lambda v: nv + nc + component[v]
    lbs, ubs = np.zeros(nv+2*nc), np.ones(nv+2*nc)
    ubs[nv:nv+nc] = 5
    ubs[nv+nc:] = nc-1
    for k,color in colors.items():
        lbs[nv+k] = ubs[nv+k] = color
    integrality = np.zeros(nv+2*nc, dtype=np.int32)
    integrality[:nv] = 1
    rr,cc,vv,lo,hi = [],[],[],[],[]
    def constraint(coefs,lower,upper):
        row = len(lo)
        for col,val in coefs.items():
            if val:
                rr.append(row); cc.append(col); vv.append(val)
        lo.append(lower); hi.append(upper)
    outrows, inrows, polerows = defaultdict(dict),defaultdict(dict),defaultdict(dict)
    for i,(S,row) in enumerate(variants):
        polerows[S][i] = 1
        for a,b in row:
            outrows[a][i] = 1
            inrows[b][i] = 1
            assert component[a] != component[b]
            # An active row preserves path color and increases chain rank.
            constraint({color_idx(a):1,color_idx(b):-1,i:5},-np.inf,5)
            constraint({color_idx(a):-1,color_idx(b):1,i:5},-np.inf,5)
            constraint({rank_idx(a):1,rank_idx(b):-1,i:nc},-np.inf,nc-1)
    for a in sorted(outs):
        constraint(outrows[a],1,1)
    for b in sorted(ins):
        constraint(inrows[b],1,1)
    for group in polerows.values():
        constraint(group,0,1)
    mat = coo_array((np.array(vv,dtype=float),(np.array(rr,dtype=np.int32),np.array(cc,dtype=np.int32))),
                    shape=(len(lo),nv+2*nc)).tocsc()
    mat.indices = mat.indices.astype(np.int32)
    mat.indptr = mat.indptr.astype(np.int32)
    objective = np.zeros(nv+2*nc)
    # Favor fewer nonempty pole groups without altering feasibility.
    objective[:nv] = 1
    return (objective,integrality,Bounds(lbs,ubs),LinearConstraint(mat,lo,hi),variants,
            {'C':C,'shift':shift,'sink':sink,'free_slots':len(outs),'nonempty_rows':nv,
             'poles':len(tables),'chain_components':nc,'constraints':len(lo)})


def solve(C, shift, sink, seconds, output):
    started = monotonic()
    objective,ints,bounds,constraints,variants,info = build(C,shift,sink)
    info['build_seconds'] = monotonic()-started
    print(json.dumps({'event':'model',**info}),flush=True)
    result = milp(objective,integrality=ints,bounds=bounds,constraints=constraints,
                  options={'time_limit':seconds,'mip_rel_gap':0,'presolve':True})
    info.update({'status':int(result.status),'message':str(result.message),
                 'total_seconds':monotonic()-started,'candidate_found':result.x is not None,
                 'formal_exclusion':False})
    if result.x is not None:
        values = result.x[:len(variants)]
        assert np.max(np.abs(values-np.round(values))) < 1e-5
        remaining = [edge for i,(_,row) in enumerate(variants) if values[i]>.5 for edge in row]
        motif = [(a+shift if a>=0 else a,b+shift if b>=0 else b) for a,b in M]
        candidate = {'C':C,'shift':shift,'sink':sink,'edges':motif+remaining}
        candidate_text = json.dumps(candidate,sort_keys=True,indent=2)+'\n'
        info['candidate_sha256'] = sha256(candidate_text.encode()).hexdigest()
        output.parent.mkdir(parents=True,exist_ok=True)
        output.with_suffix('.candidate.json').write_text(candidate_text)
        checked = replay(candidate,ROOT/'cap_replay_review_input.json')
        output.with_suffix('.replay.json').write_text(json.dumps(checked,sort_keys=True,indent=2)+'\n')
        info.update({'exact_replay_passed':True,'finite_paths':len(checked['finite_orbits']),
                     'full_problem_solved':False})
    output.parent.mkdir(parents=True,exist_ok=True)
    output.with_suffix('.receipt.json').write_text(json.dumps(info,sort_keys=True,indent=2)+'\n')
    print(json.dumps({'event':'result',**info}),flush=True)
    return info


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('C',type=int);p.add_argument('shift',type=int);p.add_argument('sink',type=int)
    p.add_argument('--seconds',type=float,default=60)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    solve(args.C,args.shift,args.sink,args.seconds,args.output)
