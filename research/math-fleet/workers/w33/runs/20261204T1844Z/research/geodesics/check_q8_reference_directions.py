"""Exact direction optimization of the immutable released Q8/682 seed."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import time
from direction_flow_search import direction_optimum, metrics, set_edge, edge_set
from verify_direction_witnesses import graph_check
from verify_direction_flow_certificate import verify

ROOT = Path(__file__).resolve().parent


if __name__ == '__main__':
    start = time.monotonic()
    source = ROOT.parent/'overlap'/'q8-683'/'reference-q8-682.json'
    raw = json.loads(source.read_text())
    n = raw['n']
    original, _, original_metrics = graph_check(n, raw['edges'])
    stars = [0] * (1 << n)
    for a, b in original:
        bit = a ^ b
        stars[a] |= bit
        stars[b] |= bit
    result = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
              'source': str(source.relative_to(ROOT.parent)),
              'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
              'scope': 'Exact eight full-direction lexicographic completions of one immutable Q8 seed; not a global search.',
              'original': original_metrics, 'directions': []}
    for i in range(n):
        opt = direction_optimum(stars, i, include_flow=True)
        dual = verify(n, original, opt)
        replacement = list(stars)
        chosen = set(opt['chosen_sites'])
        for v in range(1 << n):
            if not (v >> i) & 1:
                set_edge(replacement, v, i, v in chosen)
        new_edges = sorted(edge_set(replacement))
        _, _, new_metrics = graph_check(n, new_edges)
        record = {'direction': i, 'optimum': opt, 'independent_certificate': dual,
                  'replacement_summary': new_metrics, 'replacement_edges': new_edges}
        result['directions'].append(record)
        if new_metrics['edges'] >= 683:
            name = f'q8-direction-{i}-gain-{new_metrics["edges"]}.json'
            (ROOT/name).write_text(json.dumps({'summary': metrics(replacement), 'edges': new_edges,
                                              'source': result['source'], 'direction': i}, indent=2)+'\n')
        print('direction', i, 'count', opt['current_cardinality'], 'maximum', opt['maximum_cardinality'],
              'weight', opt['current_weight'], 'minimum', opt['minimum_weight'], new_metrics, flush=True)
    assert hashlib.sha256(source.read_bytes()).hexdigest() == result['source_sha256']
    result['seconds'] = time.monotonic()-start
    result['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['independent_verifier_sha256'] = hashlib.sha256((ROOT/'verify_direction_flow_certificate.py').read_bytes()).hexdigest()
    (ROOT/'q8-reference-direction-checks.json').write_text(json.dumps(result, indent=2)+'\n')
    print('seconds', result['seconds'], flush=True)
