"""Run upstream's own checker on a pinned candidate, reusing authenticated native Lake products."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'hosted'))
import native_lake as lake


def request():
    return json.loads((HERE / 'official-request.json').read_bytes())


def checked_sha(root, ref):
    return subprocess.check_output(['git', 'rev-parse', ref], cwd=root, text=True).strip()


def prepare():
    req = request()
    if lake.git_sha(lake.CANONICAL) != req['upstream_base'] or lake.git_sha(lake.FC) != req['formal_conjectures']:
        raise ValueError('Checkout pin mismatch')
    source = HERE / (lake.TARGET + '.lean')
    if lake.sha(source) != req['submission_sha256'] or source.stat().st_size != req['submission_bytes']:
        raise ValueError('Candidate hash or length differs from the request')
    if lake.sha(lake.CANONICAL / 'tools/check.sh') != req['checker_sha256'] or checked_sha(lake.CANONICAL, 'HEAD:tools/check.sh') != req['checker_git_blob']:
        raise ValueError('The upstream checker differs from the pinned source')
    prerequisite = 'reductions/' + lake.TARGET.removesuffix('.H1') + '.lean'
    if checked_sha(lake.CANONICAL, 'HEAD:' + prerequisite) != req['reduction_git_blob']:
        raise ValueError('The upstream target definition differs from the pinned reduction')
    dst = lake.CANONICAL / 'proofs' / source.name
    dst.parent.mkdir(exist_ok=True)
    shutil.copyfile(source, dst)
    cmd = ['python3', '-I', 'tools/lint.py', 'proofs/' + source.name, 'data/catalog.json']
    lint = subprocess.check_output(cmd, cwd=lake.CANONICAL, text=True)
    lint_result = json.loads(lint)
    if not lint_result['ok'] or lint_result['theorem'] != 'OMA.solution' or lint_result['imports'] != lake.FINAL_MODULE:
        raise ValueError('Official lint did not approve the exact proof')
    (lake.RESULTS / 'lint.json').write_text(lint)
    lake.stage()
    shutil.copyfile(source, lake.RESULTS / source.name)
    (lake.RESULTS / 'command.txt').write_text('bash tools/check.sh proofs/' + source.name + ' ../results/verdict.json\n')
    lake.write(lake.RESULTS / 'candidate-inputs.json', dict(req, lint_command=cmd,
               checker_source=checked_sha(lake.CANONICAL, 'HEAD:tools/check.sh'),
               workspace_commit=lake.git_sha(HERE), toolchain=lake_stage()['toolchain']))


def lake_stage():
    return json.loads((lake.RESULTS / 'stage-provenance.json').read_bytes())


def restore():
    req = request()
    seed = Path('native-seed').resolve()
    if lake.git_sha(seed) != req['cache_commit']:
        raise ValueError('Wrong genuine-cache commit')
    archive_dir = seed / req['cache_directory']
    donor = json.loads((archive_dir / 'stage-provenance.json').read_bytes())
    current = lake_stage()
    for name in ('source_files', 'toolchain', 'formal_conjectures', 'mathlib', 'configured_lakefile_sha256',
                 'upstream_checker_sha256', 'official_prefix_sha256'):
        if current[name] != donor[name]:
            raise ValueError('Different cached source or runtime: ' + name)
    if donor['upstream'] != req['cache_upstream_base'] or current['upstream'] != req['upstream_base']:
        raise ValueError('Unexpected donor or target upstream revision')
    if current['mathlib'] != req['mathlib'] or len(current['source_files']) != 6:
        raise ValueError('Unexpected Mathlib revision or canonical source closure')
    manifest = json.loads((archive_dir / 'lake-through-5-files.json').read_bytes())
    archive = archive_dir / 'lake-through-5.tar.gz'
    if lake.sha(archive) != req['cache_sha256'] or manifest['sha256'] != req['cache_sha256']:
        raise ValueError('Native cache archive checksum mismatch')
    members = manifest['members']
    if len(members) != 287:
        raise ValueError('Unexpected number of native archive members')
    with tarfile.open(archive, 'r:gz') as tar:
        if sorted(tar.getnames()) != sorted(members):
            raise ValueError('Native archive and manifest have different entries')
        for row in tar:
            name = Path(row.name)
            if name.is_absolute() or '..' in name.parts or not row.isfile():
                raise ValueError('Invalid native archive file')
            destination = lake.FC / name
            if name.parts[:2] != ('.lake', 'build'):
                if lake.sha(destination) != members[row.name]:
                    raise ValueError('Current staged source differs: ' + row.name)
                continue
            destination.parent.mkdir(parents=True, exist_ok=True)
            with destination.open('wb') as out:
                shutil.copyfileobj(tar.extractfile(row), out)
            if lake.sha(destination) != members[row.name]:
                raise ValueError('Changed native product: ' + row.name)
            os.utime(destination, (row.mtime, row.mtime))
    lake.write(lake.RESULTS / 'native-seed.json', {'cache_commit': req['cache_commit'], 'archive_sha256': req['cache_sha256'],
        'members': len(members), 'donor_base': donor['upstream'], 'target_base': current['upstream'],
        'matching_source_files': current['source_files'], 'unchanged_checker_sha256': current['upstream_checker_sha256']})


def check():
    lake.measured(['bash', 'tools/check.sh', 'proofs/' + lake.TARGET + '.lean', '../results/verdict.json'],
                  lake.CANONICAL, 'official', dict(os.environ, OMA_FC=str(lake.FC), OMA_CHECK_GIT_SOURCE='1'))


if __name__ == '__main__':
    lake.RESULTS.mkdir(exist_ok=True)
    operations = {'prepare': prepare, 'restore': restore, 'check': check}
    if len(sys.argv) != 2 or sys.argv[1] not in operations:
        raise SystemExit('Use prepare, restore, or check')
    operations[sys.argv[1]]()
