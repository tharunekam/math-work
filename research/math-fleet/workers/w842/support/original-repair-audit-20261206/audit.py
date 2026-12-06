#!/usr/bin/env python3
"""Authenticate original artifacts of W842 repair and native matrix jobs.
Run from the directory containing github-actions-artifact-<id>.zip files.
Does not rerun Lean or Node; checks original bytes and reported verdicts.
"""
import collections
import hashlib
import io
import json
import pathlib
import sys
import zipfile

ROOT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
PINS = {
    15980883300: (10800, 'eed904dd5c4b6d2bff983d5cf3d022533c3a8336ac807f153c18e029aedc3948'),
    15980551369: (10044, 'b0df52fe350590933a0c4f3842fe8490f606f3f56d59dcb014399928be497d18'),
    15980470172: (348275, 'cb98be0d279eb27b40cd46f55b7f740350d0487e3caf0e9b9ff4a5b6784d7694'),
    15978289286: (214472, '0dd3e4359ee6e1cb6bad4dd5ec27608f8c06951144aa428b2c2a49be560ca92a'),
    15979642213: (55200, '191c645e300ae32a24e1aec57e8e79ffde50502fc9aa2eb4aca6556bfb8bfe08'),
}
MATRIX = {
    15980883300: ('twenty', '9061f1b24a92f5a6a04f3c33e96fb21e8127ffb3', '266feac7074b7e661f77359c560055ae05b8a1dd'),
    15980551369: ('partial-intervals', '3d277fa32bc659067e340bc70b8de25552eb2823', '077b8ff433971c91c704148a20ee36c7dfcbb8f6'),
}
SOURCE_COMMIT = '8501bd09836d50619a2831b63a706f0c329337e1'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def manifest(z):
    rows = {}
    for line in z.read('SHA256SUMS').decode().splitlines():
        digest, name = line.split(None, 1)
        name = name.lstrip('*').removeprefix('./')
        assert name not in rows
        rows[name] = digest
    return rows

def inventory(z):
    names = z.namelist()
    assert len(names) == len(set(names)) and z.testzip() is None
    rows = manifest(z)
    assert set(rows) == set(names) - {'SHA256SUMS'}
    for name, digest in rows.items():
        assert sha(z.read(name)) == digest, name
    return len(rows)

report = {'scope': 'original archive authentication and native output audit; not a new Lean or Node run', 'artifacts': {}}
for aid, (size, digest) in PINS.items():
    body = (ROOT / f'github-actions-artifact-{aid}.zip').read_bytes()
    assert len(body) == size and sha(body) == digest
    with zipfile.ZipFile(io.BytesIO(body)) as z:
        assert len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None
        row = {'bytes': size, 'sha256': digest, 'crc_members': len(z.namelist())}
        if aid in MATRIX:
            stem, source_blob, expected_blob = MATRIX[aid]
            rows = manifest(z)
            # The workflow lists the original checkout paths rather than the renamed output paths.
            assert len(rows) == 3
            actual, expected = z.read('actual.json'), z.read('expected.json')
            assert actual == expected and blob(actual) == expected_blob
            assert rows['verified-' + stem + '.json'] == sha(expected)
            actual_key = next(k for k in rows if k.endswith('/actual.json'))
            assert rows[actual_key] == sha(actual)
            assert z.read('source-commit').decode().strip() == SOURCE_COMMIT
            tree = {line.split('\t', 1)[1]: line.split()[2] for line in z.read('source-tree.txt').decode().splitlines()}
            prefix = 'research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/'
            assert tree[prefix + stem + '.mjs'] == source_blob
            assert tree[prefix + 'verified-' + stem + '.json'] == expected_blob
            assert 'process_exit 0' in z.read('time.txt').decode()
            result = json.loads(actual)
            if stem == 'twenty':
                assert result['residual'] == 0
                assert all(r['tested'] == sum(r[k] for k in ['primary','alternate','prior','moduloThree','missing']) for r in result['rows'])
                row['finite_pairs_tested'] = sum(r['tested'] for r in result['rows'])
                row['literal_edges'] = result['finiteEdges']
                row['prefix_palettes'] = result['prefixPalettes']
            else:
                assert result['forward'] == result['backward']
                row['slabs'] = result['forward']['slabs']
                row['tested_gaps_per_direction'] = result['forward']['testedGaps']
            row.update(source_commit=SOURCE_COMMIT, source_blob=source_blob, source_sha256_reported=rows[stem+'.mjs'], output_blob=blob(actual), output_sha256=sha(actual), expected_actual_identical=True, source_tree_entries=len(tree), original_timing=z.read('time.txt').decode(), node=z.read('node-version.txt').decode().strip())
        else:
            row['checksums'] = inventory(z)
            if aid == 15980470172:
                inputs = json.loads(z.read('inputs.json'))
                for name, pin in inputs['files'].items():
                    source = z.read('sources/' + name)
                    assert len(source) == pin['bytes'] and sha(source) == pin['sha256'] and blob(source) == pin['git_blob']
                verdict = z.read('uniform-verdict.json')
                j = json.loads(verdict)
                assert sha(verdict) == 'fb647f2abfc00418cf4087faae447d589fb263c22fef6ef16e23a429fab4e5bb'
                assert j['ok'] and j['verdict'] == 'accepted' and j['errors'] == []
                assert j['target'] == 'OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H2'
                assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in j['log']
                assert json.loads(z.read('check-results.json'))['uniform']['exit'] == 0
                nested = next(n for n in z.namelist() if n.startswith('retained-original/') and n.endswith('.zip'))
                nested_bytes = z.read(nested)
                assert sha(nested_bytes) == '8d32c6b213a3bdc8af4b90a9519dc81eb38baabfdcf3a3af6f461a21c0598161'
                with zipfile.ZipFile(io.BytesIO(nested_bytes)) as orig:
                    row['nested_checksums'] = inventory(orig)
                    assert orig.read('retained-parent-verdict.json') == z.read('retained-parent-verdict.json')
                queue = json.loads(z.read('priority-queue.body'))
                row.update(accepted=j['target'], verdict_sha256=sha(verdict), verdict_blob=blob(verdict), sources=inputs['files'], historical_all_author_queue=queue)
            else:
                inputs = json.loads(z.read('input.json'))
                results = json.loads(z.read('module-results.json'))
                assert {m['name'] for m in inputs['modules']} == set(results)
                for m in inputs['modules']:
                    n = m['name']
                    b = z.read('sources/' + n + '.lean')
                    assert len(b) == m['bytes'] and sha(b) == m['sha256'] and blob(b) == m['blob']
                    if results[n]['status'] != 'blocked':
                        assert results[n]['source_sha256'] == m['sha256']
                failures = [n for n,r in results.items() if r['status']=='failed']
                row.update(source_commit=inputs['worker'], module_source_bindings=len(inputs['modules']), statuses=dict(collections.Counter(r['status'] for r in results.values())), failures={n:[json.loads(l) for l in z.read('modules/'+n+'.jsonl').decode().splitlines() if l.strip() and json.loads(l).get('severity')=='error'] for n in failures})
        report['artifacts'][str(aid)] = row
print(json.dumps(report, indent=2, sort_keys=True))
