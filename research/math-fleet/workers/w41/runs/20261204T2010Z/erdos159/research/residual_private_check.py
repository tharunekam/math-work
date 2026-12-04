#!/usr/bin/env python3
"""Check private fibers under residual maximum-set substitutions."""
import datetime as dt
import hashlib
import json
import platform
import sys
import time
from collections import Counter
from pathlib import Path

import lex_private_check as lex

base = lex.base


def open_neighborhood(graph, mask):
    result = 0
    for v in base.bits(mask):
        result |= graph[v]
    return result


def induced_maxima(graph, universe):
    labels = list(base.bits(universe))
    small = base.graph(len(labels), [(i, j) for i, u in enumerate(labels)
                                    for j, v in enumerate(labels[:i]) if graph[u] & (1 << v)])
    size, winners = base.maximum_independent_sets(small)
    return size, [sum(1 << labels[i] for i in base.bits(w)) for w in winners]


def fibers(graph, universe, selected):
    assert selected & ~universe == 0 and base.independent(graph, selected)
    result = {v: 0 for v in base.bits(selected)}
    for v in base.bits(universe & ~selected):
        support = graph[v] & selected
        assert support
        if support.bit_count() == 1:
            result[support.bit_length() - 1] |= 1 << v
    return result


def check_step(graph, I, old, K, U, children, counts):
    J = old['positive']
    Z = I & ~J
    A, T = Z & ~K, K & ~Z
    t = T.bit_count()
    assert A.bit_count() == t
    assert not t or t >= 3
    assert all((graph[q] & A).bit_count() >= 2 and graph[q] & (Z & ~A) == 0 for q in base.bits(T))
    V = (1 << len(graph)) - 1
    whole = fibers(graph, V, J | K)
    inside = fibers(graph, U, K)
    assert all(whole[k] == inside[k] for k in base.bits(K))
    consumed_pairs = sum((graph[b] & A).bit_count() * ((graph[b] & A).bit_count()-1) // 2 for b in base.bits(T))
    unused_pairs = t * (t-1) // 2 - consumed_pairs
    leaves = sum((graph[a] & T).bit_count() == 1 for a in base.bits(A))
    new_private_count = sum(inside[b].bit_count() for b in base.bits(T))
    assert unused_pairs >= 0 and new_private_count <= leaves + unused_pairs
    if t == 3:
        assert unused_pairs == leaves == new_private_count == 0
        counts['three_root_substitutions'] += 1
    saturated, vulnerable_sizes = [], {}
    for v in base.bits(J):
        candidates = [q for q in base.bits(V & ~J) if (graph[q] & J) == (1 << v)]
        survivors = [q for q in candidates if not (graph[q] & K)]
        assert sum(1 << q for q in survivors) == whole[v]
        vulnerable = [q for q in candidates if (graph[q] & Z & ~A) == 0]
        vulnerable_sizes[v] = len(vulnerable)
        covered = [q for q in vulnerable if graph[q] & T]
        assert set(vulnerable) == set(covered) | set(survivors)
        assert set(covered).isdisjoint(survivors)
        hit_targets = 0
        for q in covered:
            hits = graph[q] & T
            assert not (hits & hit_targets)
            hit_targets |= hits
        assert len(covered) <= t
        assert len(vulnerable) <= t + len(survivors) <= t + 2
        if not survivors:
            saturated.append(v)
            assert set(base.bits(old['private'][v])) <= set(covered)
            assert len(vulnerable) <= t
    rho = sum(bool(P) for P in inside.values())
    assert sum(bool(P) for P in whole.values()) == rho + J.bit_count() - len(saturated)
    assert rho <= len(saturated) <= J.bit_count()
    assert rho <= Z.bit_count()-t+leaves+unused_pairs
    counts['residual_maximum_substitutions'] += 1
    counts['nontrivial_substitutions'] += bool(t)
    counts['positive_residual_substitutions'] += rho > 0
    counts['strict_saturation_inequalities'] += rho < len(saturated)
    counts['positive_strict_inequalities'] += 0 < rho < len(saturated)
    return {'I': list(base.bits(I)), 'J': list(base.bits(J)), 'Z': list(base.bits(Z)),
            'U': list(base.bits(U)), 'K': list(base.bits(K)), 'A': list(base.bits(A)),
            'T': list(base.bits(T)), 'rho_residual_K': rho, 'saturated': saturated,
            'whole_positive': [v for v, P in whole.items() if P],
            'vulnerable_sizes': vulnerable_sizes, 'residual_maxima_count': len(children)}


def check(graph, counts, desired=None):
    assert base.c4_free(graph)
    a, winners = base.maximum_independent_sets(graph)
    profiles = {I: lex.profile(graph, I) for I in winners}
    j = max(p['score'][0] for p in profiles.values())
    V = (1 << len(graph)) - 1
    counts['graphs'] += 1
    counts['maximum_sets'] += len(winners)
    report = None
    for I, old in profiles.items():
        if old['score'][0] != j:
            continue
        counts['primary_optima'] += 1
        J, Z = old['positive'], old['zero']
        U = V & ~(J | open_neighborhood(graph, J))
        residual_size, children = induced_maxima(graph, U)
        assert residual_size == Z.bit_count()
        assert set(children) == {w & ~J for w in winners if w & J == J}
        assert all(not P for P in fibers(graph, U, Z).values())
        assert all((graph[q] & Z).bit_count() >= 2 for q in base.bits(U & ~Z))
        for K in children:
            step = check_step(graph, I, old, K, U, children, counts)
            if desired == (I, K):
                assert report is None
                report = step | {'alpha': a, 'primary_score': j, 'maximum_sets': len(winners),
                                 'n':len(graph), 'edges': base.edges(graph)}
    return report


def bitset(labels):
    return sum(1 << v for v in labels)


def main():
    source = Path(__file__).resolve()
    dependencies = [source, Path(lex.__file__).resolve(), Path(base.__file__).resolve()]
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in dependencies}
    start = time.monotonic()
    counts = Counter()
    def visit(graph):
        if graph:
            check(graph, counts)
        if len(graph) < 6:
            for child in base.extensions(graph):
                visit(child)
    visit(())
    exhaustive = dict(counts)
    cycle_edges = [(i,(i+1)%6) for i in range(6)]
    specified = {}
    for m in range(1,6):
        anchors, private = range(6,6+m), range(6+m,6+2*m)
        E = cycle_edges + list(zip(anchors, private)) + [(1,q) for q in private]
        I = bitset([0,2,4,*anchors]); K=bitset([1,3,5])
        w = check(base.graph(6+2*m,E),counts,(I,K))
        assert w is not None and w['primary_score']==m and len(w['saturated'])==m and w['rho_residual_K']==0
        assert w['maximum_sets']==2**m+1
        specified[f'cycle_pendant_{m}']=w
    eleven=[(0,1),(0,3),(0,6),(1,2),(2,4),(2,9),(3,5),(3,6),(3,8),(3,9),(3,10),(4,5),(4,7),(5,10),(6,7),(8,9)]
    w=check(base.graph(11,eleven),counts,(bitset([1,4,6,8,10]),bitset([0,2,5,7])))
    assert w and w['primary_score']==1 and w['rho_residual_K']==len(w['saturated'])==1
    specified['connected_equality_eleven']=w
    nineteen=cycle_edges+[(6,7),(7,1)]+[(8+x,8+y) for x,y in eleven]+[(0,8)]
    w=check(base.graph(19,nineteen),counts,(bitset([0,2,4,6,9,12,14,16,18]),bitset([1,3,5,8,10,13,15])))
    assert w and w['primary_score']==2 and w['rho_residual_K']==1 and len(w['saturated'])==2
    specified['connected_strict_positive_nineteen']=w
    assert hashes=={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in dependencies}
    receipt={'status':'PASS','exhaustive_counts_through_six':exhaustive,'total_counts':dict(counts),
             'specified_examples':specified,'inputs_sha256':hashes,'source_unchanged':True,
             'argv':[sys.executable,str(source)],'python_version':platform.python_version(),
             'cwd':str(Path.cwd()),'elapsed_seconds':time.monotonic()-start,
             'finished_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
             'lean_execution':False,'root_theorem_complete':False}
    source.with_name('residual_private_results.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':'PASS','counts':dict(counts),'elapsed_seconds':receipt['elapsed_seconds']},sort_keys=True))


if __name__=='__main__':
    main()
