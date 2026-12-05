"""Stage the official checker inputs and preserve genuine Lake products for its six prerequisites."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import threading
import time

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent.parent
CHECKER_SHA = '28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf'
FINAL_MODULE = 'OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1'
TARGET = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1'
FC = Path('formal').resolve()
CANONICAL = Path('canonical').resolve()
RESULTS = Path('results').resolve()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def sources():
    fc = json.loads((PACKET / 'checker/formal-source-provenance.json').read_bytes())
    upstream = json.loads((PACKET / 'checker/canonical-prerequisites.json').read_bytes())
    rows = [(fc['path'], fc['git_blob'])]
    for entry in reversed(upstream['prerequisites']):
        name = 'R_' + Path(entry['path']).stem.replace('.', '_') + '.lean'
        rows.append(('OMAReductions/' + name, entry['git_blob']))
    return rows


def stage():
    script = CANONICAL / 'tools/check.sh'
    if sha(script) != CHECKER_SHA:
        raise ValueError('Unexpected upstream checker SHA-256')
    marker = b'TYPE="$(field type)"\n'
    data = script.read_bytes()
    if data.count(marker) != 1:
        raise ValueError('Could not identify the end of upstream staging')
    prefix = data[:data.index(marker)]
    temporary = script.with_name('w40-native-stage.sh')
    temporary.write_bytes(prefix)
    command = ['bash', str(temporary), 'proofs/' + TARGET + '.lean', str(RESULTS / 'stage-failure.json')]
    env = dict(os.environ, OMA_FC=str(FC), OMA_CHECK_GIT_SOURCE='1')
    try:
        subprocess.run(command, env=env, cwd=CANONICAL, check=True)
    finally:
        temporary.unlink()
    materialized = {}
    for name, blob in sources():
        original = (FC / name).read_bytes()
        if hashlib.sha1(b'blob ' + str(len(original)).encode() + b'\0' + original).hexdigest() != blob:
            raise ValueError('Wrong upstream source: ' + name)
        materialized[name] = {'git_blob': blob, 'sha256': hashlib.sha256(original).hexdigest()}
    write(RESULTS / 'stage-provenance.json', {
        'command': command, 'upstream_checker_sha256': CHECKER_SHA,
        'official_prefix_sha256': hashlib.sha256(prefix).hexdigest(), 'prefix_bytes': len(prefix),
        'source_files': materialized, 'configured_lakefile_sha256': sha(FC / 'lakefile.toml'),
        'formal_conjectures': git_sha(FC), 'mathlib': git_sha(FC / '.lake/packages/mathlib'),
        'upstream': git_sha(CANONICAL), 'toolchain': subprocess.check_output(['lean', '--version'], cwd=FC, text=True).strip(),
    })


def git_sha(repo):
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()


def sample(file):
    rows = subprocess.check_output(['ps', '-eo', 'pid,comm,nlwp,pcpu,rss,etimes', '--sort=-rss'], text=True)
    result = []
    for line in rows.splitlines()[1:]:
        pid, comm, threads, cpu, rss, seconds = line.split()
        if comm not in ('lean', 'lake'):
            continue
        try:
            args = Path('/proc', pid, 'cmdline').read_bytes().decode(errors='replace').split('\0')
        except (FileNotFoundError, ProcessLookupError):
            continue
        safe = [Path(v).name for v in args if v.endswith(('.lean', '.olean', '.setup.json')) or
                v.startswith(('OMAReductions.', 'FormalConjectures.')) or v in ('--json', 'build')]
        result.append({'pid': int(pid), 'exe': comm, 'arguments': safe, 'threads': int(threads),
                       'cpu_percent': float(cpu), 'rss_kib': int(rss), 'elapsed_seconds': int(seconds)})
    memory = {s.split(':')[0]: s.split(':')[1].strip() for s in Path('/proc/meminfo').read_text().splitlines()
              if s.split(':')[0] in ('MemTotal', 'MemAvailable', 'SwapTotal', 'SwapFree')}
    record = json.dumps({'utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), 'memory': memory, 'processes': result})
    print(record, flush=True)
    print(record, file=file, flush=True)


def measured(command, cwd, label, env=None):
    print('Starting:', command, flush=True)
    start = time.monotonic()
    with (RESULTS / (label + '.log')).open('w') as log, (RESULTS / (label + '-resources.jsonl')).open('w') as metrics:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        def forward():
            for line in proc.stdout:
                print(line, end='', file=log, flush=True)
                print(line, end='', flush=True)
        reader = threading.Thread(target=forward)
        reader.start()
        while proc.poll() is None:
            sample(metrics)
            try:
                proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                pass
        reader.join()
    write(RESULTS / (label + '.json'), {'command': command, 'cwd': str(cwd), 'exit_code': proc.returncode,
          'elapsed_seconds': round(time.monotonic() - start, 3), 'stdout_and_stderr': label + '.log'})
    if proc.returncode:
        raise SystemExit(proc.returncode)


def archive(through):
    files = {Path('lakefile.toml')}
    for name, _ in sources()[:through + 1]:
        rel = Path(name)
        files.add(rel)
        lib = Path('.lake/build/lib/lean') / rel.parent
        ir = Path('.lake/build/ir') / rel.parent
        if not (FC / lib / rel.with_suffix('.olean').name).is_file() or not (FC / lib / rel.with_suffix('.trace').name).is_file():
            raise ValueError('Missing authentic Lake object or trace for ' + name)
        for folder in (lib, ir):
            files.update(p.relative_to(FC) for p in (FC / folder).glob(rel.stem + '.*') if p.is_file())
    if through == 5:
        for folder in ('.lake/build/lib/lean', '.lake/build/ir'):
            for root in (FC / folder).glob('FormalConjecturesUtil*'):
                if root.is_file():
                    files.add(root.relative_to(FC))
                else:
                    files.update(p.relative_to(FC) for p in root.rglob('*') if p.is_file())
    container = RESULTS / ('lake-through-' + str(through) + '.tar.gz')
    manifest = {str(p): sha(FC / p) for p in sorted(files)}
    with tarfile.open(container, 'w:gz', compresslevel=3) as tar:
        for name in manifest:
            tar.add(FC / name, arcname=name, recursive=False)
    write(RESULTS / ('lake-through-' + str(through) + '-files.json'),
          {'sha256': sha(container), 'members': manifest, 'through_module_index': through})
    print('Native Lake archive:', container.name, len(files), 'files,', container.stat().st_size, 'bytes', flush=True)


def build(through):
    name = sources()[through][0]
    module = '.'.join(Path(name).with_suffix('').parts)
    measured(['lake', 'build', module], FC, 'lake-through-' + str(through))
    archive(through)


def verify_cache():
    measured(['lake', '--no-build', 'build', FINAL_MODULE], FC, 'lake-no-build-recheck')


def restore():
    cache = Path('native-cache').resolve()
    container = cache / 'lake-through-5.tar.gz'
    manifest = json.loads((cache / 'lake-through-5-files.json').read_bytes())
    old = json.loads((cache / 'stage-provenance.json').read_bytes())
    current = json.loads((RESULTS / 'stage-provenance.json').read_bytes())
    for key in ('source_files', 'configured_lakefile_sha256', 'formal_conjectures', 'mathlib',
                'upstream_checker_sha256', 'official_prefix_sha256', 'upstream', 'toolchain'):
        if old[key] != current[key]:
            raise ValueError('Source/runtime mismatch: ' + key)
    if sha(container) != manifest['sha256'] or manifest['through_module_index'] != 5:
        raise ValueError('Native archive checksum mismatch')
    with tarfile.open(container, 'r:gz') as archive_file:
        if sorted(archive_file.getnames()) != sorted(manifest['members']):
            raise ValueError('Unexpected native archive members')
        for member in archive_file:
            name = Path(member.name)
            if name.is_absolute() or '..' in name.parts or not member.isfile():
                raise ValueError('Invalid cache entry')
            expected = manifest['members'][member.name]
            target = FC / name
            if name.parts[:2] != ('.lake', 'build'):
                if sha(target) != expected:
                    raise ValueError('Mismatch in current staged source: ' + member.name)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open('wb') as out:
                shutil.copyfileobj(archive_file.extractfile(member), out)
            if sha(target) != expected:
                raise ValueError('Restored native build hash mismatch: ' + member.name)
            os.utime(target, (member.mtime, member.mtime))
    write(RESULTS / 'restored.json', {'archive_sha256': manifest['sha256'], 'members': len(manifest['members'])})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operation', choices=['stage', 'build', 'verify-cache', 'restore', 'repair-cache', 'check'])
    parser.add_argument('through', nargs='?', choices=[1, 3, 5], type=int)
    args = parser.parse_args()
    RESULTS.mkdir(exist_ok=True)
    if args.operation == 'stage':
        stage()
    elif args.operation == 'build':
        if args.through is None:
            parser.error('build requires an index')
        build(args.through)
    elif args.operation == 'verify-cache':
        verify_cache()
    elif args.operation == 'restore':
        restore()
    elif args.operation == 'repair-cache':
        measured(['lake', 'build', FINAL_MODULE], FC, 'fresh-runner-native-rebuild')
        measured(['lake', '--no-build', 'build', FINAL_MODULE], FC, 'fresh-runner-no-build-after-rebuild')
    else:
        measured(['bash', 'tools/check.sh', 'proofs/' + TARGET + '.lean', str(RESULTS / 'verdict.json')],
                 CANONICAL, 'official', dict(os.environ, OMA_FC=str(FC), OMA_CHECK_GIT_SOURCE='1'))


if __name__ == '__main__':
    main()
