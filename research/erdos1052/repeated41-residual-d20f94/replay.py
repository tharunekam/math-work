"""Rebuild the repeated-41 interval and residual-index modules using two authenticated historical archives."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from zipfile import ZipFile

BASE = 'fb2b6a5d5f78d3aaff7add4431084b5e0508b2aa'
ARCHIVES = {
    'historical-replay': '5050f0f41021034974e8d7a52e85cad73025aa6cbacaed4d326b717a51e19b15',
    'prime-packet': '853d0725a5168e183ed129482d121d8457b72167e19423b521f1ccc8e49ea568',
}
SESSION = 'sess-20261208-2247-d20f94'
TOOLCHAIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
PROJECT = ['Repeated41Tail1979D20', 'Repeated41TailFactor1979D20',
           'Repeated41TailAfter1979D20', 'Repeated41TailExceptionalD20',
           'Repeated41TailInterval3000D20', 'Repeated41TailTwoGapsD20',
           'Repeated41TailResidualSquaresD20', 'Repeated41TailHalfPrimeD20',
           'Repeated41TailWingArithmeticD20', 'Repeated41TailWingPrimeSupportD20',
           'Repeated41TailMixedCofactorsD20', 'Repeated41TailMixedSupportD20',
           'Repeated41TailRootOrderD20', 'Repeated41TailOrdinaryOrderD20',
           'Repeated41TailRootScanD20', 'Repeated41TailOrdinaryScanD20',
           'Repeated41TailPrimeThresholdD20', 'Repeated41TailMixedScanD20',
           'Repeated41TailMixedRootOrderD20', 'Repeated41TailTwoPrimitivePrimesD20',
           'Repeated41TailMixedOrdinaryScanD20', 'Repeated41TailTrillionPrimesD20']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(data):
    return sha256(data).hexdigest()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('swarm_checkout', type=Path, help='math-work checkout with the pinned swarm commit')
    parser.add_argument('sources', type=Path, help='directory containing the research modules')
    parser.add_argument('build', type=Path, help='fresh output directory')
    parser.add_argument('mathlib_checkout', type=Path, help='checkout supplying the Mathlib build on LEAN_PATH')
    args = parser.parse_args()
    mathlib = subprocess.check_output(['git', '-C', str(args.mathlib_checkout), 'rev-parse', 'HEAD'], text=True).strip()
    assert mathlib == '0df444a360eaa60ab8c11dca51a86af692955474', mathlib
    build = args.build.resolve()
    build.mkdir(exist_ok=True, parents=True)
    if any(build.iterdir()):
        raise SystemExit('Choose a fresh build directory.')
    tool = subprocess.check_output(['lean', '--version'], text=True).strip()
    assert TOOLCHAIN in tool and '4.33.1' in tool
    imported_path = os.environ.get('LEAN_PATH', '')
    if not imported_path:
        raise SystemExit('Run inside the pinned Mathlib Lake environment.')
    imported = [str(Path(p).resolve()) for p in imported_path.split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *imported]), LEAN_NUM_THREADS='1')
    receipt = {'session': SESSION, 'swarm': BASE, 'lean': tool, 'mathlib': mathlib, 'archives': ARCHIVES,
               'compiler_sha256': digest(Path(shutil.which('lean')).read_bytes()),
               'checker_sha256': digest(Path(shutil.which('leanchecker')).read_bytes()),
               'reused_objects': {}, 'stages': [], 'axioms': {}}

    def git_file(path):
        return subprocess.check_output(['git', '-C', str(args.swarm_checkout), 'show', BASE + ':' + path])

    for folder, expected in ARCHIVES.items():
        prefix = 'verification/erdos1052/prime41-tail/extension-9570/' + folder + '/'
        index = json.loads(git_file(prefix + 'index.json'))
        pieces = []
        for part in index['parts']:
            data = git_file(prefix + part['file'])
            assert len(data) == part['bytes'] and digest(data) == part['sha256']
            pieces.append(data)
        packet = b''.join(pieces)
        assert digest(packet) == index['sha256'] == expected
        with ZipFile(BytesIO(packet)) as archive:
            for entry in archive.infolist():
                if entry.filename.endswith('.olean'):
                    name = Path(entry.filename).name
                    data = archive.read(entry)
                    target = build / name
                    if target.exists():
                        assert target.read_bytes() == data, name
                    target.write_bytes(data)
                    receipt['reused_objects'][name] = digest(data)
    for module in PROJECT:
        shutil.copyfile(args.sources / (module + '.lean'), build / (module + '.lean'))

    def record(module, kind, argv):
        source = (build / (module + '.lean')).read_bytes()
        start = datetime.now(timezone.utc).isoformat()
        tick = time.monotonic()
        result = subprocess.run(argv, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode()
        row = {'module': module, 'stage': kind, 'argv': argv, 'utc': start, 'exit': result.returncode,
               'seconds': round(time.monotonic() - tick, 3), 'source_sha256': digest(source),
               'log_sha256': digest(result.stdout), 'output': output}
        obj = build / (module + '.olean')
        if obj.exists():
            row['object_sha256'] = digest(obj.read_bytes())
        receipt['stages'].append(row)
        if result.returncode:
            print(output, flush=True)
            (build / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
            raise SystemExit(result.returncode)
        if module in PROJECT and kind == 'compiler':
            for decl in re.findall(r'^#print axioms (\S+)\s*$', source.decode(), re.M):
                messages = re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", output, re.M)
                relevant = [(name, ax) for name, _, ax in messages if name == decl or name.endswith('.' + decl)]
                assert len(relevant) == 1, (module, decl, output)
                name, ax = relevant[0]
                names = [token.strip() for token in ax.split(',')] if ax else []
                assert set(names) <= ALLOWED, name
                receipt['axioms'][name] = names
        print(module, kind, row['exit'], row['seconds'], flush=True)

    def compile_module(module):
        if (build / (module + '.olean')).exists():
            return
        src = build / (module + '.lean')
        if not src.exists():
            src.write_bytes(git_file('lemmas/' + module + '.lean'))
        for dep in re.findall(r'^import (\w+)\s*$', src.read_text(), re.M):
            if dep != 'Init':
                compile_module(dep)
        record(module, 'compiler', ['lean', '--root=.', '-j1', '-DElab.async=false',
                                   '-DwarningAsError=true', '-o', module + '.olean', src.name])
        record(module, 'kernel', ['leanchecker', '-v', module])

    for module in PROJECT:
        compile_module(module)
    assert len(receipt['axioms']) == 61, list(receipt['axioms'])
    (build / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')


if __name__ == '__main__':
    main()
