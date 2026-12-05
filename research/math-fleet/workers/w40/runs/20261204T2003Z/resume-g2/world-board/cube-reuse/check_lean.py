"""Check both original geometric cube-reuse modules and record their Lean kernel receipts."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import time


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    parser.add_argument('dependencies', type=Path, help='Contains the original Common.olean and RowAudit.olean')
    parser.add_argument('--lean', default='lean')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    work = args.work.resolve()
    deps = args.dependencies.resolve()
    work.mkdir(parents=True, exist_ok=True)
    pins = json.loads((root / 'input-sha256.json').read_text())
    dependencies = {'Common': pins['packed_common_object'],
                    'RowAudit': 'b6662290e75afccdacd50f3a13497e4862098825dcf17f5774b710fd86c6ad88'}
    for name, digest in dependencies.items():
        if checksum(deps / (name + '.olean')) != digest:
            raise ValueError('Incorrect dependency ' + name)
    version = subprocess.check_output([args.lean,'--version'],text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work),str(deps)]))
    all_rows = []
    for name in ['SmallCoreLemmas','SmallCoreBinding']:
        source = name + '.lean'
        obj = name + '.olean'
        if (root / source).resolve() != (work / source).resolve():
            shutil.copyfile(root / source, work / source)
        cmd = [args.lean,'-j1','-DElab.async=false','-s','131072','-o',obj,source]
        start = time.monotonic()
        run = subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
        row = {'name':name, 'command':cmd, 'exit_code':run.returncode,'stdout':run.stdout,
               'stderr':run.stderr,'elapsed_seconds':round(time.monotonic()-start,3),
               'source_sha256':checksum(work / source)}
        if run.returncode == 0:
            row['olean_sha256'] = checksum(work / obj)
        all_rows.append(row)
        report = {'proof_modules':all_rows,'lean_version':version,'dependencies':dependencies,
                  'selected_cubes':39,'original_pair_roots':413,'audited_geometric_rows':8779}
        (work / 'geometric-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
        if run.returncode or run.stderr or 'warning:' in run.stdout or 'sorryAx' in run.stdout:
            raise SystemExit('Failed ' + name)
    if len(all_rows[0]['stdout'].splitlines()) != 39 or 'W40SmallCore.selected' not in all_rows[1]['stdout']:
        raise ValueError('Wrong theorem audit output')


if __name__ == '__main__':
    main()
