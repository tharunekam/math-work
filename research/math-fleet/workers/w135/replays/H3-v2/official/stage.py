"""Bind a single checker job to its immutable canonical and submitted source bytes."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args])


def require(ok, why):
    if not ok:
        raise ValueError(why)


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def stage():
    results = Path('result')
    results.mkdir(exist_ok=True)
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'inputs.json').read_bytes())
    canon = manifest['canonical']
    candidate = os.environ['GITHUB_SHA']
    case = os.environ['CASE']
    packet = here.parent.relative_to(Path('evidence').resolve())
    reduction = manifest['items']['reduction']['path']
    paths = [reduction]
    if case != 'reduction':
        paths.append(manifest['items'][case]['path'])
    for repo, commit in [('evidence', candidate), ('canonical', canon), ('formal', os.environ['FORMAL'])]:
        require(git(repo, 'rev-parse', 'HEAD').decode().strip() == commit, repo+' revision changed')
    require(os.environ['CANONICAL'] == canon, 'Workflow canonical revision mismatch')
    require(json.loads(Path('canonical/data/catalog.json').read_bytes())['meta']['upstreamCommit'] == os.environ['FORMAL'], 'Formal Conjectures revision mismatch')
    require(Path('formal/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1', 'Unexpected Lean version')
    expected = manifest['canonical_blobs']
    require(sorted(str(p.relative_to('canonical')) for p in Path('canonical/reductions').glob('*.lean')) == sorted(p for p in expected if p.startswith('reductions/')), 'Unexpected ancestry')
    for path, blob in expected.items():
        require(git('canonical', 'rev-parse', f'{canon}:{path}').decode().strip() == blob, 'Unexpected canonical blob for '+path)
        require(git('canonical', 'hash-object', path).decode().strip() == blob, 'Canonical checkout differs for '+path)
    require(not git('canonical', 'ls-tree', canon, '--', *[i['path'] for i in manifest['items'].values()]), 'Target already present on the pinned revision')
    declared = {m['path']:m for m in manifest['items'].values()}
    all_inputs = sorted(str(packet / p) for p in declared)
    remote_inputs = git('evidence', 'ls-tree', '-r', '--name-only', candidate, '--', str(packet/'proofs'), str(packet/'reductions')).decode().splitlines()
    require(sorted(remote_inputs) == all_inputs, 'Expected the accepted split and exactly one selected proof')
    staged = {}
    for path in paths:
        meta = declared[path]
        ref = f'{candidate}:{packet/path}'
        raw = git('evidence', 'show', ref)
        require(len(raw) == meta['bytes'] and sha256(raw).hexdigest() == meta['sha256'], 'Submission digest mismatch for '+path)
        require(len(raw) <= 524288, 'Submission exceeds the official size limit')
        require(raw == (Path('evidence')/packet/path).read_bytes(), 'Materialized source differs from Git blob')
        staged[path] = {'blob':git('evidence', 'rev-parse', ref).decode().strip(), 'sha256':meta['sha256'], 'bytes':len(raw)}
        target = Path('canonical')/path
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(raw)
        copy = results/'submitted'/path
        copy.parent.mkdir(exist_ok=True,parents=True)
        copy.write_bytes(raw)
        git('canonical', 'add', '--sparse', '--', path)
    git('canonical', '-c', 'user.name=W135 verification', '-c', 'user.email=verification@users.noreply.github.com', 'commit', '-qm', 'Stage only the selected W135 inputs for isolation')
    diff = git('canonical', 'diff', '--name-status', canon, 'HEAD').decode().splitlines()
    require(sorted(diff) == sorted('A\t'+p for p in paths), 'Unexpected change to the official checker tree')
    target = paths[-1]
    with Path(os.environ['GITHUB_ENV']).open('a') as out:
        out.write('TARGET_FILE='+target+'\n')
    (results/'submission.lean').write_bytes((Path('canonical')/target).read_bytes())
    (results/'inputs.json').write_bytes((here/'inputs.json').read_bytes())
    dump(results/'binding.json', {'case':case,'canonical':canon,'formal':os.environ['FORMAL'],'mathlib':os.environ['MATHLIB'],'source_commit':candidate,'source_repository':os.environ['GITHUB_REPOSITORY'],'source_packet':str(packet),'inputs':staged,'canonical_blobs':expected,'staged_diff':diff,'staged_tree':git('canonical','rev-parse','HEAD^{tree}').decode().strip(),'staged_commit':git('canonical','rev-parse','HEAD').decode().strip()})
    pkgs = json.loads(Path('formal/lake-manifest.json').read_text())['packages']
    (results/'package-pins.tsv').write_text(''.join(p['name']+'\t'+p['rev']+'\n' for p in pkgs))
    with (results/'lint.json').open('wb') as out, (results/'lint.stderr').open('wb') as err:
        lint = subprocess.run(['python3','-I','tools/lint.py',target,'data/catalog.json'],cwd='canonical',stdout=out,stderr=err)
    (results/'lint.exit').write_text(str(lint.returncode)+'\n')
    lint.check_returncode()
    require(json.loads((results/'lint.json').read_bytes())['ok'], 'Official lint failed')


if __name__ == '__main__':
    stage()
