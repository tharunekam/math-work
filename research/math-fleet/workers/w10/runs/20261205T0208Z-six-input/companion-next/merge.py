"""Merge attributable completed charts and independently test every numerical example received."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from math import prod
from pathlib import Path
import gzip
import json
import sys

from driver import VERIFIED, vecs

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent


def read(path):
    data = path.read_bytes()
    return json.loads(gzip.decompress(data) if path.suffix == '.gz' else data)


def files_in_manifest(path):
    return {name: h for h, name in (line.split('  ', 1) for line in path.read_text().splitlines())}


def evidence(path):
    row = read(path)
    slopes = [int(x) for x in row['abc']]
    marks = [(int(x), int(y)) for x, y in row['ordinary_roots']]
    assert len(slopes) == 3 and slopes == sorted(set(slopes)) and min(slopes) > 0
    assert len(marks) == len(set(x for x, y in marks)) == 6
    for x, y in marks:
        assert x > 0 and y > 0 and y*y == prod(a*x+1 for a in slopes)
    return {'file': str(path), 'abc': row['abc'], 'ordinary_roots': row['ordinary_roots'],
            'reported_vector_binding': row['source_vector_equality']}


def merge(directories):
    expected = {(level, i, j) for level in (6, 7) for i in range(len(vecs(level))) for j in range(4)}
    covered = {}
    ordinary = []
    unfinished_artifacts = []
    input_manifests = []
    pins = files_in_manifest(HERE/'SOURCE.sha256')
    for folder in directories:
        for file in sorted((folder/'candidates').glob('*.json')):
            ordinary.append(evidence(file))
        manifest = folder/'SHA256SUMS'
        if not manifest.is_file():
            unfinished_artifacts.append(str(folder))
            continue
        hashes = files_in_manifest(manifest)
        for name, digest in hashes.items():
            candidate = folder/name
            assert candidate.resolve().is_relative_to(folder.resolve())
            assert sha256(candidate.read_bytes()).hexdigest() == digest, candidate
        assert {'request.json','summary.json','retry.txt'} <= hashes.keys()
        req = read(folder/'request.json')
        level, part = req['level'], req['part']
        assert level in (6, 7) and req['parts'] == 12 and 0 <= part < 12
        assert req['source_sha256'] == pins
        vectors = vecs(level)
        assert req['vectors'] == [list(v) for v in vectors]
        targets = {tuple(x) for x in req['target_charts']}
        assert len(targets) == len(req['target_charts']) and all((level,i,j) in expected and i%12 == part for i,j in targets)
        done = set()
        for i, j in targets:
            name = f'charts/{i:03}-{j}.json.gz'
            if name not in hashes:
                continue
            row = read(folder/name)
            assert row['vector'] == [*vectors[i],j] and row['index'] == i
            if row['status'] not in VERIFIED:
                continue
            assert row['stage'] == 'complete'
            row.pop('elapsed_seconds')
            digest = sha256(json.dumps(row, sort_keys=True,separators=(',',':')).encode()).hexdigest()
            key = (level,i,j)
            assert covered.get(key,digest) == digest, f'inconsistent verified chart at {key}'
            covered[key] = digest
            done.add(f'{i}:{j}')
        summ = read(folder/'summary.json')
        remaining = {f'{i}:{j}' for i,j in targets} - done
        assert done == set(summ['verified_chart_ids']) and remaining == set(summ['remaining_chart_ids'])
        assert remaining == set((folder/'retry.txt').read_text().splitlines())
        input_manifests.append({'level':level,'part':part,'checkout':req['checkout'],
                                'manifest':sha256(manifest.read_bytes()).hexdigest()})
    missing = sorted(expected - covered.keys())
    retry = defaultdict(list)
    for level,i,j in missing:
        retry[level,i%12].append(f'{i}:{j}')
    return {'status':'verified_both_shells' if not missing else 'incomplete',
            'expected':len(expected),'verified':len(covered),'missing_count':len(missing),
            'verified_by_level':{level:sum(k[0]==level for k in covered) for level in (6,7)},
            'candidates_verified_by_integer_multiplication':ordinary,
            'partial_artifacts_without_final_manifest':unfinished_artifacts,
            'input_manifests':input_manifests,
            'retry_jobs':[{'level':l,'part':p,'only':v} for (l,p),v in sorted(retry.items())]}


if __name__ == '__main__':
    ap=ArgumentParser()
    ap.add_argument('artifacts',type=Path,nargs='+')
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--retry-plan',type=Path,required=True)
    a=ap.parse_args()
    result=merge(a.artifacts)
    a.report.write_text(json.dumps(result,indent=2)+'\n')
    a.retry_plan.write_text(json.dumps(result['retry_jobs'],indent=2)+'\n')
    print(result['status'],result['verified'],'of',result['expected'],
          'candidates',len(result['candidates_verified_by_integer_multiplication']))
