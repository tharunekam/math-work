"""Build normal W102 coordinator records from independently audited positive-prefix receipts."""
import argparse
import json
import sys
from hashlib import sha256
from pathlib import Path


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('scope', 'census', 'output-directory'):
        parser.add_argument('--' + key, type=Path, required=True)
    parser.add_argument('--trigger', required=True)
    parser.add_argument('--geometry', type=Path)
    parser.add_argument('--positive-third-slice', type=Path)
    parser.add_argument('--direct-prunes', type=Path)
    return parser.parse_args()


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def main():
    args = arguments()
    sys.path.insert(0, str(args.scope.resolve()))
    import extend as engine

    raw = args.census.read_bytes()
    census = json.loads(raw)
    fixed = census['input_hosts']
    node = engine.ident(fixed)
    children = engine.audit(census, fixed)
    require(engine.ident(fixed[:2]) == '3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7', 'Unexpected root')
    require(len(args.trigger) == 40 and all(c in '0123456789abcdef' for c in args.trigger), 'Bad trigger')
    out = args.output_directory

    def publish(path, data):
        path = out / path
        path.parent.mkdir(parents=True, exist_ok=True)
        buf = data if isinstance(data, bytes) else engine.canonical(data) + b'\n'
        if path.exists():
            require(path.read_bytes() == buf, 'Conflicting result for ' + str(path))
        else:
            path.write_bytes(buf)

    def geometry_record(hosts, cases):
        record = {'sample': 323, 'source_commit': engine.SOURCE, 'wide_commit': '43632892ae860022331c6357198d9d4972ce89c4',
                  'first_host_case_id': 3, 'second_host_case_id': 1392, 'case_indices_one_based': True,
                  'depth': len(hosts), 'prefix_sha256': engine.ident(hosts), 'input_hosts': hosts, 'ambient_completion_proved': False}
        names = ['third_host_case_id', 'fourth_host_case_id', 'fifth_host_case_id', 'sixth_host_case_id']
        record.update(zip(names, cases))
        record['signed_path_after_second_host'] = cases
        return record

    summary = {'node': node, 'root_index': 3, 'root_index_base': 1, 'depth': len(fixed), 'input_hosts': fixed,
               'source_commit': engine.SOURCE, 'roots_commit': engine.ROOTS, 'root_census_sha256': engine.ROOT_HASH,
               'trigger_commit': args.trigger, 'run_id': None, 'run_attempt': None, 'sample': 323,
               'selected_orbit': census['selected_orbit_zero_based'], 'signed_placements': len(census['witnesses']),
               'outcomes': census['outcomes'], 'survivors': children, 'enumeration_exhausted': True,
               'receipt_sha256': sha256(raw).hexdigest(), 'full_prefixes_awaiting_model_verification': [],
               'ambient_completion_proved': False}
    require(len(fixed) < 35, 'Full prefixes require a separate unverified model record')
    publish('nodes/' + node + '.json', summary)
    publish('receipts/' + node + '.json', raw)

    if args.direct_prunes:
        positive_keys = {engine.ident(fixed + [child]) for child in children}
        for key, record in read(args.direct_prunes).items():
            require(key in positive_keys and record['status'] == 'EXCLUDED' and record['prefix_sha256'] == key, 'Bad direct certificate')
            publish('pruned/' + key + '.json', record)
    if args.positive_third_slice:
        part = read(args.positive_third_slice)
        for row in part['rows']:
            if row['classification'] != 'SURVIVES_BOUNDED_SCREENS':
                continue
            record = geometry_record(part['parent_hosts'] + [row['host']], [row['case']])
            geom = row['geometry']
            record.update(status='UNRESOLVED', reason=geom['unresolved'], metrics=geom['metrics'],
                          completed_rounds=geom['rounds'], global_stage=row['stage'], global_status=row['code'],
                          independent_local_replay=row['independent_local_replay'], global_necessary_checks=row['detail'])
            publish('geometry/' + record['prefix_sha256'] + '.json', record)
    if args.geometry:
        proof = read(args.geometry)
        require(proof['fixed_prefix'] == node and proof['canonical_census_sha256'] == sha256(raw).hexdigest(), 'Proof attached to wrong census')
        rows = proof.get('tested_descendants', proof.get('tested_fourth_hosts'))
        parent_cases = proof.get('fixed_case_ids_after_second', [proof['third_host_case']])
        require([r['host'] for r in rows] == children and len(fixed) == 2 + len(parent_cases), 'Wrong children')
        for child in rows:
            record = geometry_record(fixed + [child['host']], parent_cases + [child['case']])
            geom = child['geometry']
            if geom['status'] == 'EXCLUDED':
                record.update(status='EXCLUDED', obstruction=geom['obstruction'], certificate=geom['certificate'])
                kind = 'pruned'
            else:
                raw_geom = geom.get('geometry', {})
                record.update(status='UNRESOLVED', reason=raw_geom.get('unresolved', geom.get('reason', 'No positive certificate')),
                              metrics=raw_geom.get('metrics', []), completed_rounds=raw_geom.get('rounds', 0),
                              global_stage='survived', global_status=0, independent_local_replay=child['independent_local_replay'],
                              global_necessary_checks=child['global_necessary_checks'])
                kind = 'geometry'
            require(record['prefix_sha256'] == child['node'], 'Child belongs to another path')
            publish(kind + '/' + child['node'] + '.json', record)
    print('Packaged', node, len(census['witnesses']), 'placements,', len(children), 'canonical survivors')


if __name__ == '__main__':
    main()
