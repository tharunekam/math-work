"""Strict compile, fresh kernel replay and all public theorem axiom reports."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, time

p = argparse.ArgumentParser()
p.add_argument('--lean-root', type=Path, required=True)
p.add_argument('--dependency-root', type=Path, action='append', default=[])
a = p.parse_args()
root = Path(__file__).resolve().parent
source = root / 'SunCoreCapacityA639.lean'
module = Path('lemmas/SunCoreCapacityA639.lean')
(root / module).parent.mkdir(exist_ok=True)
(root / module).write_bytes(source.read_bytes())
env = os.environ.copy()
env['PATH'] = str(a.lean_root / 'bin') + os.pathsep + env['PATH']
env['LEAN_PATH'] = os.pathsep.join(map(str, [root, *a.dependency_root]))
lean = str(a.lean_root / 'bin/lean')
flags = ['-DwarningAsError=true', '-DElab.async=false',
         '-DmaxHeartbeats=4000000', '-DmaxRecDepth=4096']
sha = lambda b: hashlib.sha256(b).hexdigest()
receipt = dict(session='sess-20261210-0037-a639', source_sha256=sha(source.read_bytes()),
               source_bytes=source.stat().st_size, cwd=str(root), lean_path=env['LEAN_PATH'],
               status='PENDING', commands=[])

def run(name, command):
    start = time.monotonic()
    r = subprocess.run(command, cwd=root, env=env, capture_output=True, timeout=600)
    for stream in ['stdout', 'stderr']:
        (root / (name + '.' + stream)).write_bytes(getattr(r, stream))
    entry = dict(name=name, command=command, exit_code=r.returncode,
                 seconds=round(time.monotonic()-start, 3),
                 stdout_sha256=sha(r.stdout), stderr_sha256=sha(r.stderr),
                 stdout_bytes=len(r.stdout), stderr_bytes=len(r.stderr))
    receipt['commands'].append(entry)
    (root / 'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(entry), flush=True)
    if r.returncode:
        print(r.stdout.decode(errors='replace'), r.stderr.decode(errors='replace'), flush=True)
        raise SystemExit(r.returncode)
    return r

receipt['lean_version'] = run('version', [lean, '--version']).stdout.decode().strip()
run('compile', [lean, *flags, '-o', str(module.with_suffix('.olean')), str(module)])
run('kernel', [str(a.lean_root / 'bin/leanchecker'), '--fresh', '--verbose',
               'lemmas.SunCoreCapacityA639'])
names = re.findall(r'^theorem (\w+)', source.read_text(), re.M)
(root / 'Audit.lean').write_text('module\nprelude\nimport lemmas.SunCoreCapacityA639\n' +
    ''.join('#print axioms SunCoreCapacityA639.'+n+'\n' for n in names))
run('axioms', [lean, *flags, 'Audit.lean'])
receipt['public_theorems'] = ['SunCoreCapacityA639.'+n for n in names]
receipt['olean_sha256'] = sha((root / module.with_suffix('.olean')).read_bytes())
receipt['status'] = 'STRICT_COMPILE_KERNEL_AND_AXIOM_REPORTS_COMPLETE'
(root / 'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
