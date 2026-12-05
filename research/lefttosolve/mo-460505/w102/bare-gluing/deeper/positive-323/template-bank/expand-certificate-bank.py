"""Minimize new actual geometry certificates against bare specimen 323 and test clause implication."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import random
import runpy
import sys


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def require(test, message):
    if not test:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('canonical', 'geometry', 'bank', 'old-clauses', 'original-three', 'direct-prunes', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--continuations', nargs='*', type=Path, default=[])
    args = parser.parse_args()
    sys.path.insert(0, str(args.geometry.resolve()))
    import verify_wide as verify
    from advance import direct_table
    verify.add = lru_cache(maxsize=220000)(verify.add)
    verify.sub = lru_cache(maxsize=220000)(verify.sub)
    verify.neg = lru_cache(maxsize=2187)(verify.neg)
    make_base = runpy.run_path(str(args.canonical / 'screen-one-bose-orbit.py'))['make_base']
    model = make_base(323)
    bare = verify.source_table(args.canonical, 323)
    previous = load(args.bank)
    existing = set(previous['proof_bank'])
    existing.update(sha256(canon(entry['proof'])).hexdigest() for entry in load(args.original_three)['proof_bank'])
    old_clauses = {frozenset(tuple(v) for v in entry['required_extra_projective_defects'])
                   for entry in previous['forbidden_conjunctions'] + load(args.old_clauses)['clauses']}
    hypotheses = {}

    def record(hosts, proof):
        digest = sha256(canon(proof)).hexdigest()
        if digest not in existing:
            hypotheses.setdefault((digest, sha256(canon(hosts)).hexdigest()), (hosts, proof))

    for row in load(args.direct_prunes).values():
        record(row['input_hosts'], row['certificate'])
    for path in args.continuations:
        result = load(path)
        for child in result['tested_fourth_hosts']:
            outcome = child['geometry']
            if outcome['status'] == 'EXCLUDED':
                record(result['fixed_hosts'] + [child['host']], outcome['certificate'])

    new_proofs = {}
    clauses = {}
    for index, ((digest, host_digest), (hosts, proof)) in enumerate(sorted(hypotheses.items()), 1):
        directed = dict(bare)
        for h in hosts:
            directed = direct_table(directed, model['long_orbit_seeds'][h['orbit']], h)
        kind = verify.replay(directed, proof)
        assignments = sorted((d, t) for d, t in directed.items() if d < verify.neg(d) and d not in bare)

        @lru_cache(maxsize=None)
        def verifies(support):
            data = dict(bare)
            for d, t in support:
                data[d] = data[verify.neg(d)] = t
            try:
                return verify.replay(data, proof) == kind
            except ValueError:
                return False

        rng = random.Random(int(digest[:12], 16))
        orders = [assignments.copy(), assignments[::-1]]
        for _ in range(3):
            order = assignments.copy()
            rng.shuffle(order)
            orders.append(order)
        supports = set()
        for order in orders:
            remaining = set(assignments)
            while True:
                before = len(remaining)
                for pair in order:
                    if pair in remaining and verifies(tuple(sorted(remaining - {pair}))):
                        remaining.remove(pair)
                if before == len(remaining):
                    break
            support = tuple(sorted(remaining))
            require(verifies(support) and all(not verifies(tuple(sorted(remaining - {pair}))) for pair in remaining),
                    'Support is not individually minimal for its exact replay')
            supports.add(support)
        for support in supports:
            clauses.setdefault(support, set()).add(digest)
        new_proofs.setdefault(digest, {'certificate': proof, 'original_kind': kind, 'sources': []})['sources'].append(
            {'full_exemplar_hosts': hosts, 'prefix_sha256': host_digest})
        print('Minimized', index, '/', len(hypotheses), 'new certificate supports', sorted(map(len, supports)), flush=True)

    output_clauses = []
    for s, proof_ids in sorted(clauses.items(), key=lambda item: (len(item[0]), item[0])):
        prior_subset = any(old <= set(s) for old in old_clauses)
        output_clauses.append({'required_extra_projective_defects': s, 'count': len(s),
                               'proof_sha256': sorted(proof_ids), 'implied_by_previous_31': prior_subset})
    require(len(old_clauses) == 31, 'Unexpected baseline')
    result = {'sample': 323, 'canonical_source_commit': 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
              'verification_source_commit': '43632892ae860022331c6357198d9d4972ce89c4',
              'prior_deeper_bank_commit': 'e0205d63d6b81813645f4f2a1efb661d6d45bb11',
              'base_signed_directions': len(bare), 'previous_clauses': len(old_clauses),
              'baseline_distinct_proof_digests': len(existing), 'distinct_new_proof_digests': len(new_proofs),
              'full_exemplar_count': len(hypotheses), 'proof_bank': new_proofs, 'forbidden_conjunctions': output_clauses,
              'clause_meaning': 'No completion of this bare specimen can contain all listed assignments at both signs of each direction.',
              'ambient_completion_proved': False}
    args.output.write_bytes(canon(result) + b'\n')
    print('Derived', len(output_clauses), 'clauses,', sum(not c['implied_by_previous_31'] for c in output_clauses),
          'not implied by any of the previous clauses.', flush=True)


if __name__ == '__main__':
    main()
