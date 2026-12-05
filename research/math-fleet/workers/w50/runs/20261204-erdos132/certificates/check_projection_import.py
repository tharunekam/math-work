"""Replay the public universal theorem with no numeric or terminal certificate imports on disk."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

from run_projected_root import CORE


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('support', type=Path)
    p.add_argument('aggregate', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    for directory, modules in [(args.support, CORE), (args.aggregate, ['ProjectionExhaustive'])]:
        for m in modules:
            primary = directory / (m + '.olean')
            if not primary.is_file():
                raise FileNotFoundError(primary)
            for f in directory.glob(m + '.olean*'):
                shutil.copyfile(f, out / f.name)
    m = 'ProjectionPublicReplay'
    source = out / (m + '.lean')
    source.write_text("""module
public import ProjectionExhaustive
public section
namespace Erdos132.Coverage.ProjectionPublicReplay
open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.ProjectionFinish Erdos132.Coverage.TriangleJoin
theorem exhaustive (i : Id) (hi : sites i = 6) (he : excluded i = false) (t : Triple) :
    Classified (ambient (codes i) t) :=
  ProjectionExhaustive.exhaustive i hi he t
end Erdos132.Coverage.ProjectionPublicReplay
#print axioms Erdos132.Coverage.ProjectionPublicReplay.exhaustive
""")
    env = dict(os.environ, LEAN_PATH=str(out))
    cmd = ['lean', '-j1', '-o', m + '.olean', m + '.lean']
    r = subprocess.run(cmd, cwd=out, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(r.stdout, end='')
    log = out / (m + '.log')
    log.write_text(r.stdout)
    r.check_returncode()
    audit = Path(__file__).resolve().parent.parent / 'checks/audit_lean_log.py'
    subprocess.run([sys.executable, str(audit), str(source), str(log)], check=True)
    files = sorted([*out.glob('*.olean*'), source, log])
    (out / 'sha256sums.txt').write_text(''.join(
        hashlib.sha256(f.read_bytes()).hexdigest() + '  ' + f.name + '\n' for f in files))
    print('Independent public-module import passed; exit status 0')


if __name__ == '__main__':
    main()
