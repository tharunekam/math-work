"""Check GitHub's archive digest and print original OMA or Lean receipts for an explicitly pinned W29 run."""
import argparse
import base64
import hashlib
import io
import json
import re
import subprocess
import time
import zipfile


def gh(path):
    return subprocess.check_output(['gh', 'api', path])


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_one(data, member):
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        return archive.read(member)


def export(item, run, commit, kind):
    repo = 'repos/tharunekam/math-work'
    name = item['name']
    if kind == 'stock':
        match = re.fullmatch(r'w29-stock-(mo-361229(?:\.[RH][1-4])+)-' + commit, name)
        if not match:
            return
    else:
        if name != 'w29-zero-dimension-probe-' + commit + '-1':
            return
    data = gh(repo + '/actions/artifacts/' + str(item['id']) + '/zip')
    if 'sha256:' + sha256(data) != item['digest']:
        raise ValueError('GitHub artifact digest mismatch')
    inner = read_one(data, 'receipt.zip' if kind == 'stock' else 'probe-receipt.zip')
    with zipfile.ZipFile(io.BytesIO(inner)) as archive:
        for line in archive.read('SHA256SUMS').decode().splitlines():
            want, key = line.split(maxsplit=1)
            if sha256(archive.read(key.lstrip('*'))) != want:
                raise ValueError('Inner receipt checksum mismatch')
        report = {'workflow_run': str(run), 'run_url': f'https://github.com/tharunekam/math-work/actions/runs/{run}',
                  'name': name, 'official_artifact_sha256': sha256(data), 'inner_sha256': sha256(inner)}
        if kind == 'stock':
            verdict = json.loads(archive.read('verdict.json')) if 'verdict.json' in archive.namelist() else {}
            accepted = json.loads(archive.read('acceptance.json')) if 'acceptance.json' in archive.namelist() else {}
            if accepted:
                assert verdict['verdict'] == 'accepted' and accepted['official_checker_exit'] == 0
                assert set(accepted['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
                assert sha256(archive.read('inputs/' + accepted['path'])) == accepted['sha256']
            report.update(verdict=verdict.get('verdict'), reason=verdict.get('reason'), acceptance=accepted)
        else:
            config = json.loads(archive.read('probe_request.json'))
            outcome = json.loads(archive.read('probe-result.json'))
            assert config['source_sha256'] == outcome['source_sha256'] == sha256(archive.read('probe.lean'))
            errors = []
            axioms = {}
            for line in archive.read('research-lean.stdout.log').decode().splitlines():
                if not line.startswith('{'):
                    continue
                lean = json.loads(line)
                if lean.get('severity') == 'error':
                    errors.append([lean.get('fileName'), lean.get('pos'), lean['data']])
                msg = lean.get('data', '')
                if ' depends on axioms:' in msg:
                    decl, ax = msg.split(' depends on axioms:', 1)
                    axioms[decl.strip("'")] = [s.strip() for s in ax.strip().strip('[]').split(',') if s.strip()]
            if outcome['compiler_exit_code'] == 0:
                assert set(config['requested_helper_axiom_reports']) == set(axioms)
                assert all(set(al) <= {'propext', 'Classical.choice', 'Quot.sound'} for al in axioms.values())
            report.update(probe_result=outcome, errors=errors, axioms=axioms,
                          command=json.loads(archive.read('research-lean.invocation.json')),
                          requested_helper_axiom_reports=config['requested_helper_axiom_reports'])
        print('W29_EVIDENCE ' + json.dumps(report, separators=(',', ':')), flush=True)
        encoded = base64.b64encode(inner).decode()
        # The log keeps each original archive recoverable even without a local command runner.
        for start in range(0, len(encoded), 6000):
            print(f'W29_ARCHIVE {name} {start} {encoded[start:start + 6000]}', flush=True)
        print(f'W29_END {name} {len(encoded)}', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('run', type=int)
    parser.add_argument('commit')
    parser.add_argument('kind', choices=['stock', 'unrestricted'])
    args = parser.parse_args()
    assert re.fullmatch('[0-9a-f]{40}', args.commit)
    path = f'repos/tharunekam/math-work/actions/runs/{args.run}'
    exported = set()
    # Collect independently completed matrix jobs without requiring siblings to pass.
    for attempt in range(65):
        info = json.loads(gh(path))
        assert info['head_sha'] == args.commit and info['head_branch'] == 'research/math-fleet/w29'
        expected_workflow = 'w29-official-tree.yml' if args.kind == 'stock' else 'w29-zero-dimension.yml'
        assert info['path'] == '.github/workflows/' + expected_workflow
        for artifact in json.loads(gh(path + '/artifacts?per_page=100'))['artifacts']:
            if artifact['id'] not in exported:
                export(artifact, args.run, args.commit, args.kind)
                exported.add(artifact['id'])
        if info['status'] == 'completed':
            print(f'Received {len(exported)} artifacts for completed run {args.run}.', flush=True)
            return
        if attempt < 64:
            time.sleep(45)
    print(f'Received {len(exported)} artifacts. Source run {args.run} is still active.', flush=True)


if __name__ == '__main__':
    main()
