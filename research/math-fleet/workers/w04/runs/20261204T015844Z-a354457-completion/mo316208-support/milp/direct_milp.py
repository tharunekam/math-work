"""Root-owned numerical search; every returned graph is checked exactly.

HiGHS is used only to suggest integral candidates. Its status is not an
unsatisfiability certificate or a Lean proof. This script does not publish.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import sys
import time

import numpy as np
import scipy
from scipy.sparse import coo_array
from scipy.optimize._highspy import _core as highs

HERE = Path(__file__).resolve().parent
SUPPORT = HERE.parent


def snapshot_sources(run_name):
    snap = HERE / (run_name + '-sources')
    (snap / 'search').mkdir(parents=True, exist_ok=True)
    manifest = []
    for name in ['direct_cap.py', 'translated_sat.py', 'wide_extension.py', 'three_bridge.py']:
        src = SUPPORT / 'search' / name
        raw = src.read_bytes()
        (snap / 'search' / name).write_bytes(raw)
        manifest.append({'path': 'search/' + name, 'sha256': hashlib.sha256(raw).hexdigest()})
    shutil.copytree(SUPPORT / 'input', snap / 'input', dirs_exist_ok=True)
    sys.path.insert(0, str(SUPPORT / 'search' / 'solver-deps'))
    sys.path.insert(0, str(snap / 'search'))
    return manifest


def exact_residues(edges):
    """Independent decomposition in the variable n, using Fraction throughout."""
    values = defaultdict(Fraction)
    for a, b in edges:
        if a >= 0 and b >= 0:
            assert a != b
            values[Fraction(a+b, 2)] += Fraction(1, 2*(b-a))
        else:
            assert (a < 0) != (b < 0)
            u, ell, sign = (a, -b, 1) if b < 0 else (b, -a, -1)
            values[Fraction(u+ell)] += Fraction(sign, 2*ell)
            values[Fraction(u-ell)] -= Fraction(sign, 2*ell)
    return {str(k): str(v) for k, v in values.items() if v}


def directed_cycles(edges):
    outgoing = dict(edges)
    assert len(outgoing) == len(edges)
    assert len({b for a, b in edges}) == len(edges)
    seen = set()
    result = []
    for start in outgoing:
        chain, index = [], {}
        v = start
        while v in outgoing and v not in seen:
            if v in index:
                cycle = chain[index[v]:]
                result.append([(u, outgoing[u]) for u in cycle])
                break
            index[v] = len(chain)
            chain.append(v)
            v = outgoing[v]
        seen.update(chain)
    return result


def main(args):
    provenance = snapshot_sources(args.output.stem)
    from direct_cap import prepare, restrict_group, prime_powers
    from wide_extension import midpoint_candidates, input_data

    if args.extra:
        extra = [tuple(e) for e in json.loads(args.extra.read_text())]
        C, seed, bulk, out_slots, in_slots = input_data(104)
        fixed = seed + extra
        assert not exact_residues(fixed)
        assert not directed_cycles(bulk+fixed)
        assert {a for a,b in extra if a>=0} <= set(out_slots)
        assert {b for a,b in extra if b>=0} <= set(in_slots)
        out_slots = sorted(set(out_slots)-{a for a,b in extra})
        in_slots = sorted(set(in_slots)-{b for a,b in extra})
        parents = {}
        def root(v):
            if v not in parents: parents[v] = v
            if parents[v] != v: parents[v] = root(parents[v])
            return parents[v]
        for a,b in bulk+fixed:
            ra,rb = root(a),root(b)
            assert ra != rb
            parents[ra] = rb
        O = {v:root(v) for v in out_slots}
        I = {v:root(v) for v in in_slots}
    else:
        C, fixed, bulk, O, I = prepare()
        extra = [(4,-2),(7,5),(1,3)]
    groups, _ = midpoint_candidates(O, I)
    entries = []
    exact_groups = []
    for midpoint, raw in sorted(groups.items()):
        weights, scale = restrict_group([e for e in raw if O[e[0]] != I[e[1]]])
        if weights:
            row = []
            for edge, weight in weights.items():
                row.append((len(entries), weight))
                entries.append(edge)
            exact_groups.append((midpoint, row, scale))
    ix = {edge: j for j, edge in enumerate(entries)}
    N = len(entries)
    out_rows, in_rows = defaultdict(list), defaultdict(list)
    for j, (a, b) in enumerate(entries):
        out_rows[a].append(j)
        in_rows[b].append(j)
    rows, lower, upper = [], [], []

    def add(row, lo, hi):
        rows.append(row)
        lower.append(lo)
        upper.append(hi)

    for _, row, _ in exact_groups:
        add(row, 0, 0)
    for a in O:
        add([(j, 1) for j in out_rows[a]], 0, 0 if a==args.sink else 1)
    for b in I:
        add([(j, 1) for j in in_rows[b]], 0, 0 if b==args.source else 1)
    target = len(O) - 1
    add([(j, 1) for j in range(N)], 0, target)
    # F is 1 precisely when target arcs are present. Partial graphs may have
    # one vertex missing both incidences; a full cap must have distinct ends.
    full = N
    add([(j, 1) for j in range(N)] + [(full, -1)], -np.inf, target-1)
    add([(j, 1) for j in range(N)] + [(full, -target)], 0, np.inf)
    for v in set(O) & set(I):
        add([(full, 1)] + [(j, -1) for j in out_rows[v]+in_rows[v]], -np.inf, 0)
    for edge, j in ix.items():
        reverse = ix.get(edge[::-1])
        if reverse is not None and j < reverse:
            add([(j, 1), (reverse, 1)], 0, 1)

    # Add exact redundant divisibility equations with integer quotients. These
    # strengthen the numerical relaxation; final acceptance is still exact.
    nvar = N+1
    col_lo, col_hi = [0.0]*nvar, [1.0]*nvar
    quotient_rows = []
    for _, row, scale in exact_groups:
        for modulus in prime_powers(scale):
            norm = [(j,(w+modulus//2)%modulus-modulus//2) for j,w in row]
            norm = [(j,w) for j,w in norm if w]
            if len(norm)<2: continue
            lo = -(-sum(min(w,0) for _,w in norm)//modulus)
            hi = sum(max(w,0) for _,w in norm)//modulus
            add(norm+[(nvar,-modulus)],0,0)
            quotient_rows.append((nvar,norm,modulus))
            col_lo.append(float(lo)); col_hi.append(float(hi)); nvar += 1
    norm = [(j,int(a%2==0)-int(b%2==0)) for j,(a,b) in enumerate(entries) if a%2 != b%2]
    add(norm+[(nvar,-4)],0,0)
    quotient_rows.append((nvar,norm,4))
    col_lo.append(-float(len(O))); col_hi.append(float(len(O))); nvar += 1

    ri, ci, vv = [], [], []
    for r, row in enumerate(rows):
        for j, value in row:
            ri.append(r); ci.append(j); vv.append(value)
    mat = coo_array((np.array(vv, dtype=float), (ri, ci)), shape=(len(rows), nvar)).tocsc()
    lp = highs.HighsLp()
    lp.num_col_, lp.num_row_ = nvar, len(rows)
    lp.col_cost_ = [-1.0]*N + [0.0]*(nvar-N)
    lp.col_lower_, lp.col_upper_ = col_lo, col_hi
    lp.row_lower_, lp.row_upper_ = lower, upper
    lp.integrality_ = [highs.HighsVarType.kInteger]*nvar
    lp.a_matrix_.format_ = highs.MatrixFormat.kColwise
    lp.a_matrix_.num_col_, lp.a_matrix_.num_row_ = nvar, len(rows)
    lp.a_matrix_.start_ = mat.indptr.astype(np.int32)
    lp.a_matrix_.index_ = mat.indices.astype(np.int32)
    lp.a_matrix_.value_ = mat.data

    solver = highs._Highs()
    assert solver.setOptionValue('threads', args.threads) == highs.HighsStatus.kOk
    solver.setOptionValue('output_flag', False)
    solver.setOptionValue('mip_rel_gap', 0.0)
    solver.setOptionValue('mip_abs_gap', 0.0)
    solver.setOptionValue('random_seed', args.seed)
    solver.setOptionValue('mip_feasibility_tolerance', 1e-8)
    assert solver.passModel(lp) == highs.HighsStatus.kOk
    best = []
    if args.hint:
        best = [tuple(e) for e in json.loads(args.hint.read_text())['hh_edges']]
        assert set(best) <= set(ix)
        assert not exact_residues(fixed+best)
        assert not directed_cycles(bulk+fixed+best)
        hint = highs.HighsSolution()
        hv = [float(e in set(best)) for e in entries] + [float(len(best)==target)] + [0.0]*(nvar-N-1)
        for j,norm,modulus in quotient_rows:
            numerator = sum(w*int(hv[i]) for i,w in norm)
            assert numerator % modulus == 0
            hv[j] = numerator//modulus
        hint.col_value = hv
        hint.value_valid = True
        assert solver.setSolution(hint) == highs.HighsStatus.kOk
    started = time.monotonic()
    report = {'kind': 'numerical candidate search, not proof', 'C': C,
              'fixed_extra_groups': extra, 'arc_variables': N, 'variables': nvar,
              'forced_source': args.source, 'forced_sink': args.sink,
              'target_hh_count': target, 'scipy': scipy.__version__,
              'highs': solver.version(), 'source_snapshot': provenance,
              'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'iterations': [], 'best_acyclic_hh_count': len(best)}
    print(json.dumps({k:v for k,v in report.items() if k not in ['source_snapshot','iterations']}), flush=True)
    cut_keys = set()
    for step in range(args.iterations):
        solver.setOptionValue('time_limit', args.seconds)
        solver.run()
        sol, info = solver.getSolution(), solver.getInfo()
        status = str(solver.getModelStatus())
        entry = {'iteration': step, 'status': status, 'wall_seconds': round(time.monotonic()-started,3),
                 'mip_nodes': int(info.mip_node_count)}
        if not sol.value_valid:
            entry['candidate'] = None
            report['iterations'].append(entry)
            args.output.write_text(json.dumps(report, indent=2)+'\n')
            print(json.dumps(entry), flush=True)
            break
        floats = np.array(sol.col_value)
        rounded = np.rint(floats).astype(int)
        assert np.max(np.abs(floats-rounded)) < 1e-5
        chosen = [e for e,j in ix.items() if rounded[j]]
        assert all(x in [0,1] for x in rounded[:N+1])
        assert not exact_residues(fixed+chosen), 'Rejected a numerically feasible but nonzero exact residue'
        assert max(Counter(a for a,b in chosen).values(), default=0) <= 1
        assert max(Counter(b for a,b in chosen).values(), default=0) <= 1
        cycles = directed_cycles(bulk+fixed+chosen)
        entry.update(hh_count=len(chosen), cycles=len(cycles), exact_residue_pass=True)
        if not cycles and len(chosen)>len(best):
            best = chosen
            report['best_acyclic_hh_count'] = len(best)
            (HERE/'best-acyclic.json').write_text(json.dumps({'hh_count':len(best),'hh_edges':best})+'\n')
        if len(chosen)==target and not cycles:
            source = list(set(I)-{b for a,b in chosen})
            sink = list(set(O)-{a for a,b in chosen})
            assert len(source)==len(sink)==1 and source!=sink
            candidate = {'C':C,'source':source[0],'sink':sink[0],'edges':fixed+chosen}
            (HERE/'upper-candidate.json').write_text(json.dumps(candidate)+'\n')
            entry['candidate'] = 'upper-candidate.json; independent infinite-tail review required'
        for cycle in cycles:
            selected = tuple(sorted(ix[e] for e in cycle if e in ix))
            assert selected
            if selected not in cut_keys:
                cut_keys.add(selected)
                assert solver.addRow(-np.inf,len(selected)-1,len(selected),np.array(selected,dtype=np.int32),np.ones(len(selected))) == highs.HighsStatus.kOk
        report['iterations'].append(entry)
        args.output.write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps(entry), flush=True)
        if entry.get('candidate') or ('kOptimal' in status and not cycles):
            break
    report['elapsed_seconds'] = round(time.monotonic()-started,3)
    report['cycle_cuts'] = len(cut_keys)
    args.output.write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--hint', type=Path)
    p.add_argument('--extra', type=Path)
    p.add_argument('--source', type=int)
    p.add_argument('--sink', type=int)
    p.add_argument('--seconds', type=int, default=60)
    p.add_argument('--iterations', type=int, default=5)
    p.add_argument('--threads', type=int, default=1)
    p.add_argument('--seed', type=int, default=413)
    main(p.parse_args())
