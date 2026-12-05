"""Recompile the uniform-gap theorem and replay it with the independent Lean kernel."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().with_name('UniformGap.lean')
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin', required=True, type=Path)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    bindir = args.bin.resolve()
    version = subprocess.check_output([bindir / 'lean', '--version'], text=True).strip()
    if PIN not in version:
        raise ValueError(f'Expected Lean 4.33.1 at {PIN}')
    commands = []
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        shutil.copyfile(SOURCE, directory / SOURCE.name)
        env = dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ['PATH'], LEAN_PATH=str(directory))
        for cmd in (['lean', '-j1', '-DwarningAsError=true', '-o', 'UniformGap.olean', 'UniformGap.lean'],
                    ['leanchecker', 'UniformGap']):
            r = subprocess.run(cmd, cwd=directory, env=env, capture_output=True, text=True)
            commands.append({'command':cmd, 'exit':r.returncode, 'stdout':r.stdout, 'stderr':r.stderr})
            if r.returncode or r.stderr:
                raise RuntimeError(commands[-1])
        if 'depends on axioms: [propext, Classical.choice, Quot.sound]' not in commands[0]['stdout']:
            raise ValueError('Unexpected axiom report')
    result = {'theorem':'SunUniformGap.uniform_downward_gap','scope':'Every n ≥ 2. The constructed representation can have positive error.',
              'lean':version,'source_sha256':sha256(SOURCE.read_bytes()).hexdigest(),'runs':commands}
    output = json.dumps(result, indent=2, ensure_ascii=False)+'\n'
    if args.receipt:
        args.receipt.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
