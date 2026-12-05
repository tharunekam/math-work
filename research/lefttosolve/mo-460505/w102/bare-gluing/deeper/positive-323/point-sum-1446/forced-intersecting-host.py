"""Classify all signed completions of a forced vector host for a nonzero third-point sum."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys


def need(truth, message):
    if not truth:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('canonical', 'geometry', 'shortdomain', 'checker', 'period-ranges', 'output'):
        parser.add_argument('--'+key, type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.geometry.resolve()))
    from verify_wide import source_table, rep, neg, line, sub
    from advance import cut_certificate

    baseline = source_table(args.canonical, 323)
    native_exclusions = set(read(args.shortdomain/'direct-census.json')['excluded_short_directions'])
    native_exclusions.update(read(args.shortdomain/'planes/planes-complete.json')['additional_forbidden_shorts'])
    native_exclusions.add(1446)
    need(len(native_exclusions) == 126, 'Unexpected prior short-direction corpus')
    raw_hash = sha256(args.checker.read_bytes()).hexdigest()
    need(raw_hash == '9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862', 'Unexpected binary')
    validator = ctypes.CDLL(str(args.checker.resolve()))
    check = runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))['check']
    table = ctypes.c_short*2187
    old = {frozenset(line(u,s)): s for u,s in baseline.items() if s}
    need(len(old) == 36, 'Expected 36 disjoint original long-line supports')

    scope = []
    ranges = {}
    for file in sorted(args.period_ranges.glob('*.json')):
        doc = read(file)
        ranges[file.name] = sha256(file.read_bytes()).hexdigest()
        scope.extend(r['sum'] for r in doc['rows'] if r['status'] == 'UNRESOLVED')
    need(len(scope) == len(set(scope)), 'Duplicate label in the caller domain')
    selected = {}
    for t in sorted(scope):
        G = frozenset(line(1446,t))
        intersections = [K for K in old if G & K]
        if not intersections:
            continue
        need(len(intersections) == 1 and len(G & intersections[0]) == 1, 'Require exactly one shared projective point')
        K = intersections[0]
        a = min(K-G)
        H = {a} | set(G)
        for g in G:
            H |= line(a,g)
        need(len(H)==13 and K <= H and len(G | K)==7, 'Expected a projective plane spanned by both supports')
        lines = sorted({tuple(sorted(line(x,y))) for x,y in combinations(sorted(H),2)})
        need(len(lines)==13, 'Invalid PG(2,3)')
        D = dict(baseline)
        for u in G-{rep(t)}:
            for d in [u,neg(u)]:
                need(D.setdefault(d,t) == t, 'Rooted new long line disagrees with the bare case')
        oldsum = old[K]
        armset = (G-{rep(t)}) | (K-{rep(oldsum)})
        need(len(armset)==6, 'Two line orbits cannot reuse an assigned arm')
        available = H - armset
        candidates = []
        for tri in combinations(sorted(available),3):
            pts = set(tri)
            Q = line(tri[0],tri[1])
            if not pts <= Q:
                continue
            hole, = Q-pts
            short = sorted(available-pts)
            need(len(short)==4, 'Expected four short projective directions')
            for signed in (hole,neg(hole)):
                row = {'arms':list(tri),'sum':signed,'short':short}
                T = dict(D)
                conflict = []
                for u in H:
                    val = signed if u in pts else 0 if u in short else D[u]
                    for d in [u,neg(u)]:
                        if T.setdefault(d,val) != val:
                            conflict.append([d,T[d],val])
                if conflict:
                    row.update(status='prescribed conflict',conflicts=sorted(conflict))
                else:
                    closed = [L for L in lines if all(not T[u] or rep(T[u]) in L for u in L)]
                    clashes = sorted(native_exclusions & set(short))
                    if closed:
                        row.update(status='closed nine-point vector subspace',projective_line=closed[0])
                    elif clashes:
                        row.update(status='forbidden short direction',directions=clashes)
                    else:
                        stage,code,details = check(validator,table(*(T.get(u,-1) for u in range(2187))))
                        row.update(status=stage,code=code,details=details)
                        if stage=='mandatory triangle':
                            row['certificate']=cut_certificate(T,[0,details[0],details[1]],code)
                            need(row['certificate']['size']==details[2],'Physical replay disagreed')
                candidates.append(row)
        total=Counter(r['status'] for r in candidates)
        selected[t] = {'new_support':sorted(G),'prior_support':sorted(K),'prior_sum':oldsum,'shared':sorted(K&G),'forced_vector_host':sorted(H),
                       'total':dict(total),'signed_placements':candidates,'all_placements_excluded':not total['survived']}
        print('sum',t,'signed',len(candidates),dict(total),flush=True)
    output = {'sample':323,'direction':1446,'domain_sum_ranges':ranges,'unexcluded_input_labels':len(scope),
              'forced_by_support_intersection':len(selected),'original_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
              'geometry_source':'43632892ae860022331c6357198d9d4972ce89c4','checker_sha256':raw_hash,
              'cases':selected,'excluded_labels':[t for t,rec in selected.items() if rec['all_placements_excluded']],
              'ambient_completion_proved':False}
    args.output.write_text(json.dumps(output,sort_keys=True,separators=(',',':'))+'\n')
    print('Completed forced supports',len(selected),'eliminated sums',output['excluded_labels'],flush=True)


if __name__ == '__main__':
    main()
