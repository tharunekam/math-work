#!/usr/bin/env python3
"""Verify the exact two candidate tables and every residual support-19 case of primary 1664."""
import argparse
import json
from pathlib import Path


def read(path):
    return json.loads(path.read_bytes())


def ternary_sum(left, right):
    if not (left or right):
        return 0
    return (left % 3 + right % 3) % 3 + 3 * ternary_sum(left // 3, right // 3)


def verify(study, release_path):
    release = read(release_path)
    assert release['specimen'] == 323 and release['hypothesis'] == [1297, 33]
    original = read(study / release['starting_secondary_ledger'])
    assert original['primary_template'] == 1664 and original['native_mark'] == [35, 112]
    assert original['signed_tables_checked'] == 13068 and original['primitive_eligible'] == 164
    assert original['exclusions_through_coset_class'] == 1
    assert original['exclusions_through_pencil'] == 42
    residual = {(i, r['unconditioned_row'][1]) for i, r in enumerate(original['cases'])
                if r['outcome'] == 'retained' and r['unconditioned_row'][0] == 19}
    assert len(residual) == original['retained'] == 121
    spec = read(study / '../../fixed-host-quotient.json')
    assert spec['primary_tables'] == [release['forced_primary_1660']['table'],
                                      release['candidate_primary_1664']['table']]
    c = spec['catalogue']
    mark = release['original_bose_mark']
    assert mark['row_indices'] in c['specification']
    points = []
    for j, row in enumerate(mark['row_indices']):
        value = 0
        for digit in c['rows'][row]:
            value = value * 3 + digit
        points.append(3 * value + (c['phases'][row] + (j == 2)) % 3)
    assert points == [27, 4, 81] == mark['original_points']
    assert ternary_sum(points[0], ternary_sum(points[1], points[2])) == mark['signed_sum'] == 112
    assert ternary_sum(points[0], ternary_sum(points[1], points[1])) == mark['difference'] == 35

    for stage in release['case_index_and_secondary_row_history']:
        raw = read(study / stage['record'])
        if stage['checkpoint'] == 84:
            record = next(p for p in raw['remaining'] if p['primary'] == 1664)
            next_stage = {tuple(q) for q in record['unclassified_case_index_and_row']}
        else:
            assert raw['after_completed_original'] == stage['checkpoint']
            record = next(p for p in raw['primary_models'] if p['primary'] == 1664)
            next_stage = {tuple(q[:2]) for q in record['unclassified']}
        delta = {tuple(q) for q in stage['excluded_case_and_row']}
        assert len(delta) == len(stage['excluded_case_and_row'])
        assert next_stage <= residual and residual - next_stage == delta
        residual = next_stage

    final_cases = {tuple(q) for q in release['final_case_rows']}
    assert final_cases == residual == {(151, 3697), (152, 3698), (154, 2114)}
    packet = read(study / 'positive-after-216/last-three-primary1664.json')
    assert {(r['original'], r['native'][1]) for r in packet['originals']} == final_cases
    assert packet['signed_models_checked'] == 2984 and packet['mandatory_domains_checked'] == 33
    last = read(study / 'remaining-after-231.json')
    domains = {d['primary']: d['unclassified'] for d in last['primary_models']}
    assert domains[1664] == [] and len(domains[1660]) == 60
    assert int(last['after_completed_original']) + int(last['remaining_total']) == 291
    forced = dict(spec['primary_tables'][0])
    rejected = dict(spec['primary_tables'][1])
    delta = sorted([d, t] for d, t in forced.items() if t != rejected[d])
    assert delta == release['new_explicit_forced_cells']
    print(json.dumps({'primary': 1664, 'residual_rows_checked': 121,
                      'remaining_under_1664': 0, 'remaining_primary': 1660,
                      'remaining_original_1660_secondary_tables': len(domains[1660]),
                      'new_forced_cells': delta}, separators=(',', ':')))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('study', type=Path)
    cli.add_argument('release', type=Path)
    args = cli.parse_args()
    verify(args.study.resolve(), args.release)
