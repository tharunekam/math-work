"""Finite lexicographic full-coordinate normalization of two fixed Q6 graphs.

Uses the exact direction optimizer; the independent flow verifier is run
separately on the final six direction optima. No global optimality claim.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import time
from check_direction_witnesses import summary, optimize
from verify_direction_witnesses import replay_direction, graph_check

ROOT = Path(__file__).resolve().parent


def directional_terms(n, edges):
    d = [0] * (1 << n)
    for a, b in edges:
        d[a] += 1
        d[b] += 1
    values = []
    for i in range(n):
        total = 0
        for v in range(1 << n):
            if (v >> i) & 1:
                continue
            kept = (v, v^(1<<i)) in edges
            w = d[v]+d[v^(1<<i)]-2*kept+1
            total += (2*kept-1)*(w-n)
        values.append(total)
    assert sum(values) == 4*summary(n, edges)['D']
    return values


if __name__ == '__main__':
    start = time.monotonic()
    result = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
              'scope': 'Full-direction lexicographic local normalization, not global extremality.',
              'inputs': []}
    for name in ['star-local-positive-D.json', 'pair-variance-positive-D.json']:
        path = ROOT.parent/'overlap'/name
        raw = json.loads(path.read_text())
        n = raw['summary']['n']
        edges = {tuple(sorted(e)) for e in raw['edges']}
        initial = summary(n, edges)
        steps = []
        sweeps = 0
        while True:
            changed = False
            final_optima = []
            for i in range(n):
                old = summary(n, edges)
                opt = optimize(n, edges, i)
                new = opt['maximum_count_summary']
                if (new['edges'], -new['degree_energy']) > (old['edges'], -old['degree_energy']):
                    edges = {tuple(e) for e in opt['maximum_count_edges']}
                    steps.append({'direction': i,
                                  'before': {k: old[k] for k in ['edges', 'degree_energy', 'D']},
                                  'after': {k: new[k] for k in ['edges', 'degree_energy', 'D']}})
                    changed = True
                final_optima.append(opt)
            sweeps += 1
            if not changed:
                break
            assert sweeps < 100
        final = summary(n, edges)
        for opt in final_optima:
            assert opt['maximum_count_summary']['edges'] == final['edges']
            assert opt['maximum_count_summary']['degree_energy'] == final['degree_energy']
        graph_check(n, sorted(edges))
        certificates = [replay_direction(n, edges, opt) for opt in final_optima]
        graph_name = 'direction-normalized-'+str(initial['edges'])+'.json'
        graph_data = {'summary': final, 'edges': sorted(edges),
                      'provenance': {'source': str(path.relative_to(ROOT.parent)),
                                     'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                                     'normalization_steps': steps}}
        (ROOT/graph_name).write_text(json.dumps(graph_data, indent=2)+'\n')
        data = {'source': str(path.relative_to(ROOT.parent)), 'initial': initial,
                'final_graph': graph_name, 'final': final,
                'directional_centered_weight_terms': directional_terms(n, edges),
                'sweeps': sweeps, 'steps': steps,
                'exact_directional_optima': final_optima,
                'independent_optimality_certificates': certificates}
        result['inputs'].append(data)
        print(json.dumps({k: v for k, v in data.items()
                          if k not in ['exact_directional_optima', 'independent_optimality_certificates']}, indent=2), flush=True)
    result['seconds'] = time.monotonic()-start
    result['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['optimizer_sha256'] = hashlib.sha256((ROOT/'check_direction_witnesses.py').read_bytes()).hexdigest()
    result['verifier_sha256'] = hashlib.sha256((ROOT/'verify_direction_witnesses.py').read_bytes()).hexdigest()
    (ROOT/'direction-normalization-checks.json').write_text(json.dumps(result, indent=2)+'\n')
    print('seconds', result['seconds'], flush=True)
