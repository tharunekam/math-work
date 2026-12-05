"""Bind the upstream-sized C00 source archive to disjoint original-checker jobs."""
import argparse
import json
import os
import re
from pathlib import Path

import official as o

WORKER = Path('research/math-fleet/workers/w113')
REQUEST = Path('evidence') / WORKER / 'release/physical/early-c00-request.json'
PACKAGE = Path('package')


def emit(name, value):
    with open(os.environ['GITHUB_OUTPUT'], 'a') as handle:
        print(f'{name}={value}', file=handle)


def load_request():
    request = o.read(REQUEST)
    o.need(re.fullmatch('[0-9a-f]{40}', request['package_commit']) and
           re.fullmatch('[0-9a-f]{64}', request['archive_sha256']) and
           isinstance(request['cases'], int) and request['cases'] > 0, 'invalid C00 kernel request')
    return request


def stage(request, raw, manifest, dest):
    o.need(manifest['region'] == 0 and manifest['sha256'] == request['archive_sha256'],
           'physical C00 archive differs from launch request')
    targets = [row['file'] for row in manifest['physical_cases']]
    o.need(len(targets) == len(set(targets)) == request['cases'], 'incorrect C00 target count')
    proposed = {}
    source = dest / 'source'
    o.add_tar(raw, manifest, targets, source, proposed)
    for row in manifest['physical_cases']:
        path = row['file']
        o.need(row['sha256'] == proposed[path] and row['source_bytes'] == (source / path).stat().st_size,
               'source registration differs from restored C00 file')
    assignments = o.limited_lanes(targets, source)
    flat = [t for group in assignments for t in group]
    o.need(set(flat) == set(targets) and len(flat) == len(set(flat)) and
           all(1 <= len(group) <= 4 for group in assignments), 'overlapping or omitted C00 official target')
    (dest / 'sources.tar.xz').write_bytes(raw)
    o.write(dest / 'manifest.json', {'upstream': o.OLD, 'formal': o.FORMAL_REV, 'mathlib': o.MATHLIB,
            'files': proposed, 'archive_sha256': manifest['sha256'], 'assignments': assignments,
            'late_start': len(assignments), 'package_commit': request['package_commit'], 'cases': len(targets)})
    return assignments


def prepare():
    request = load_request()
    o.need(o.run('git','rev-parse','HEAD',cwd=PACKAGE) == request['package_commit'], 'incorrect C00 source checkout')
    raw, manifest = o.load_parts(PACKAGE / WORKER / 'release/physical/C00', 0)
    lanes = stage(request, raw, manifest, o.STAGE)
    emit('windows', json.dumps(o.windows(0, len(lanes)), separators=(',', ':')))
    print(f'Authenticated {request["cases"]} C00 files across {len(lanes)} disjoint official checker lanes.', flush=True)


def check(part):
    manifest = o.read(o.STAGE / 'manifest.json')
    request = load_request()
    o.need(all(request[k] == manifest[k] for k in ('package_commit','archive_sha256','cases')) and
           0 <= part < len(manifest['assignments']), 'incorrect C00 lane inputs')
    dest = o.RESULTS / f'lane{part}'
    o.write(dest / 'allocation.json', {'region': 0, 'lane': part, 'lane_count': len(manifest['assignments']),
            'all_nonoverlapping_targets': request['cases'], 'archive_sha256': request['archive_sha256'],
            'package_commit': request['package_commit']})
    o.check(part)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('phase', choices=('request','prepare','check'))
    parser.add_argument('--part', type=int)
    args = parser.parse_args()
    if args.phase == 'request': emit('package_commit', load_request()['package_commit'])
    elif args.phase == 'prepare': prepare()
    else: check(args.part)
