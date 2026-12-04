"""Modest Q7/Q8 direction-plus-star search and Q8/682 plateau probes.

Fixed budget: twelve greedy starts in each dimension and eight one-sweep
tie perturbations of the immutable Q8 seed. Every accepted update
preserves or improves the true edge-count/minimum-energy objective.
No unsuccessful outcome is an asymptotic or exhaustive exclusion.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import random
import time
from direction_flow_search import greedy, normalize, direction_optimum, set_edge, edge_set, metrics
from verify_direction_witnesses import graph_check
from verify_direction_flow_certificate import verify

ROOT = Path(__file__).resolve().parent


def freeze_if_special(record, label):
    special = record['summary']['D'] > 0 or (record['summary']['n'] == 8 and record['summary']['edges'] >= 683)
    if special:
        path = ROOT/(label+'.json')
        path.write_text(json.dumps(record, indent=2)+'\n')
        print('SPECIAL', path.name, record['summary'], flush=True)
    return special


if __name__ == '__main__':
    start = time.monotonic()
    records = []
    for n in [7, 8]:
        for seed in range(12):
            rng = random.Random(400000*n+seed)
            stars = greedy(n, rng)
            result = normalize(stars, rng, True)
            result.update({'start_type': 'random_greedy', 'seed': seed})
            for certificate in result['direction_certificates']:
                verify(n, result['edges'], certificate)
            records.append(result)
            freeze_if_special(result, f'direction-star-large-q{n}-seed{seed}')
        local = [r for r in records if r['summary']['n'] == n]
        print('DIMENSION', n, 'starts12', 'maxEdges', max(r['summary']['edges'] for r in local),
              'maxD', max(r['summary']['D'] for r in local), flush=True)

    seed_path = ROOT.parent/'overlap'/'q8-683'/'reference-q8-682.json'
    seed_hash = hashlib.sha256(seed_path.read_bytes()).hexdigest()
    seed_data = json.loads(seed_path.read_text())
    for trial in range(8):
        rng = random.Random(800000+trial)
        stars = [0] * 256
        for a, b in seed_data['edges']:
            stars[a] |= a ^ b
            stars[b] |= a ^ b
        order = list(range(8))
        rng.shuffle(order)
        moves = 0
        for i in order:
            before = metrics(stars)
            opt = direction_optimum(stars, i, rng)
            chosen = set(opt['chosen_sites'])
            old = {v for v in range(256) if not (v >> i) & 1 and (stars[v] >> i) & 1}
            if chosen == old:
                continue
            for v in range(256):
                if not (v >> i) & 1:
                    set_edge(stars, v, i, v in chosen)
            after = metrics(stars)
            assert (after['edges'], -after['degree_energy']) >= (before['edges'], -before['degree_energy'])
            graph_check(8, sorted(edge_set(stars)))
            moves += 1
            if after['edges'] >= 683:
                (ROOT/f'q8-plateau-immediate-trial{trial}.json').write_text(json.dumps(
                    {'summary': after, 'edges': sorted(edge_set(stars)), 'trial': trial, 'direction': i}, indent=2)+'\n')
                print('IMMEDIATE_GAIN', trial, i, after, flush=True)
        result = normalize(stars, rng, True)
        result.update({'start_type': 'q8_682_one_sweep_plateau', 'trial': trial, 'plateau_moves': moves})
        for certificate in result['direction_certificates']:
            verify(8, result['edges'], certificate)
        records.append(result)
        freeze_if_special(result, f'direction-star-q8-reference-trial{trial}')
        print('PLATEAU', trial, 'moves', moves, result['summary'], flush=True)
    assert hashlib.sha256(seed_path.read_bytes()).hexdigest() == seed_hash
    receipt = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'Twelve Q7 and twelve Q8 greedy starts; eight one-sweep reference-seed plateau trials. Finite search only.',
               'seconds': time.monotonic()-start, 'immutable_q8_source_sha256': seed_hash,
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'independent_flow_verifier_sha256': hashlib.sha256((ROOT/'verify_direction_flow_certificate.py').read_bytes()).hexdigest(),
               'records': records}
    (ROOT/'direction-large-search.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print('COMPLETED', len(records), 'records;', receipt['seconds'], 'seconds', flush=True)
