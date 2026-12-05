"""Check the downloaded Actions ZIP and bind each reported chart to the source and job."""
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path, PurePosixPath
from zipfile import ZipFile
import argparse
import gzip
import json
import sys

from driver import VERIFIED, vecs

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent


def verify_candidate(row):
    coeffs = list(map(int, row['abc']))
    assert coeffs == sorted(set(coeffs)) and len(coeffs) == 3 and min(coeffs) > 0
    marks = [(int(x), int(y)) for x, y in row['ordinary_roots']]
    assert len({x for x, _ in marks}) == len(marks) == 6
    assert all(x > 0 and y > 0 and prod(a*x+1 for a in coeffs) == y*y for x, y in marks)
    return {'abc': row['abc'], 'ordinary_roots': row['ordinary_roots']}


def inspect(archive, digest, commit, level, part):
    assert sha256(archive.read_bytes()).hexdigest() == digest
    vectors = vecs(level)
    candidates = []
    charts = {}
    statuses = Counter()
    with ZipFile(archive) as zipfile:
        files = {entry.filename for entry in zipfile.infolist() if not entry.is_dir()}
        assert len(files) == sum(not entry.is_dir() for entry in zipfile.infolist())
        assert all(not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts for name in files)
        assert zipfile.read('source.txt').decode().strip() == commit
        assert 'sympy==1.14.0' in zipfile.read('packages.txt').decode().lower().splitlines()
        # Preserve positive number-theoretic evidence even if its symbolic chart was interrupted.
        for name in sorted(files):
            if name.startswith('math/candidates/') and name.endswith('.json'):
                candidates.append(verify_candidate(json.loads(zipfile.read(name))))
        if 'math/SHA256SUMS' not in files:
            return dict(archive_sha256=digest, source=commit, level=level, part=part,
                        status='missing_final_manifest', candidates=candidates, chart_ids=[])
        manifest = zipfile.read('math/SHA256SUMS')
        entries = {}
        for line in manifest.decode().splitlines():
            expected, name = line.split('  ', 1)
            assert name not in entries
            assert sha256(zipfile.read('math/'+name)).hexdigest() == expected
            entries[name] = expected
        assert {'summary.json', 'request.json', 'retry.txt'} <= entries.keys()
        assert all(not f.startswith(('math/candidates/', 'math/charts/')) or f[5:] in entries for f in files if not f.endswith(('.tmp','.partial')))
        request = json.loads(zipfile.read('math/request.json'))
        summary = json.loads(zipfile.read('math/summary.json'))
        assert (request['level'], request['part'], request['parts'], request['checkout']) == (level, part, 12, commit)
        assert request['vectors'] == list(map(list, vectors))
        pins = {name: h for h, name in (s.split('  ', 1) for s in (HERE/'SOURCE.sha256').read_text().splitlines())}
        assert request['source_sha256'] == pins
        assert all(sha256((HERE/k).read_bytes()).hexdigest() == v for k,v in pins.items())
        targets = request['target_charts']
        assert len(set(map(tuple,targets))) == len(targets)
        labels = set()
        for i,j in targets:
            assert 0 <= i < len(vectors) and i%12 == part and 0 <= j < 4
            label = f'{i}:{j}'
            labels.add(label)
            name = f'charts/{i:03}-{j}.json.gz'
            if name not in entries:
                statuses['missing'] += 1
                continue
            record = json.loads(gzip.decompress(zipfile.read('math/'+name)))
            assert record['index'] == i and record['vector'] == [*vectors[i],j]
            status = record['status']
            statuses[status] += 1
            if status not in VERIFIED:
                continue
            assert record['stage'] == 'complete'
            record.pop('elapsed_seconds')
            charts[label] = sha256(json.dumps(record,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        missing = sorted(labels - charts.keys())
        assert set(charts) == set(summary['verified_chart_ids'])
        assert set(missing) == set(summary['remaining_chart_ids']) == set(zipfile.read('math/retry.txt').decode().splitlines())
        assert statuses == summary['statuses']
        assert set(summary['candidate_files']) == {f.split('/')[-1] for f in files if f.startswith('math/candidates/') and f.endswith('.json')}
    return dict(archive_sha256=digest, source=commit, level=level, part=part, status=summary['status'],
                manifest_sha256=sha256(manifest).hexdigest(), candidates=candidates, chart_ids=charts,
                remaining=missing, statuses=dict(statuses))


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('archive',type=Path)
    parser.add_argument('digest')
    parser.add_argument('commit')
    parser.add_argument('level',type=int,choices=[6,7])
    parser.add_argument('part',type=int,choices=range(12))
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    report=inspect(args.archive,args.digest,args.commit,args.level,args.part)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'level':args.level,'part':args.part,'charts':len(report['chart_ids']),'candidates':report['candidates'],'status':report['status']}))
