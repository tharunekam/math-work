from pathlib import Path
import fcntl, subprocess, hashlib, json, os, signal, time, datetime, re

root = Path('/workspace/scratch/c7d3a459ceaa')
run = Path(__file__).resolve().parent.parent
src = run / 'DensityPreservingBins.lean'
data = src.read_bytes()
rec = run / 'receipts'
project = root / 'lean-project'
runtime = Path('/workspace/scratch/993f2fea07fd/lean-env')
lean = str(runtime / 'lean-4.33.1-linux/bin/lean')
cmd = [lean, '-j1', '--stdin', '-DautoImplicit=false', '-DwarningAsError=true']
env = os.environ.copy()
manifest = json.loads((project / 'lake-manifest.json').read_text())
paths = [runtime / 'lean-4.33.1-linux/lib/lean']
paths += [runtime / 'formal-conjectures/.lake/packages' / p['name'] / '.lake/build/lib/lean'
          for p in manifest['packages']]
paths += [project / '.lake/build/lib/lean']
env['LEAN_PATH'] = ':'.join(map(str, paths))
env['LEAN_NUM_THREADS'] = '1'
started = time.monotonic()
receipt = {
    'kind': 'research_helper_kernel_and_axiom_check', 'full_target_complete': False,
    'source_sha256': hashlib.sha256(data).hexdigest(), 'source': str(src),
    'command': cmd, 'stdin_source': str(src), 'cwd': str(project),
    'formal_conjectures': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib': '0df444a360eaa60ab8c11dca51a86af692955474',
    'worker_checkpoint_before_check': 'b87ee2bef1104c3ea3d1f2e1d0e0e3fa3e78b437',
    'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'forbidden_tokens': re.findall(r'\b(?:sorry|admit|axiom|native_decide)\b', data.decode()),
}
with open(project / '.runtime/research-compile.lock', 'a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    receipt['lock_acquired_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt['queue_seconds'] = time.monotonic() - started
    print(json.dumps({'acquired_at': receipt['lock_acquired_at'], 'source': src.name}), flush=True)
    process = subprocess.Popen(cmd, cwd=project, env=env, stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(data, timeout=600)
        code = process.returncode
    except (subprocess.TimeoutExpired, KeyboardInterrupt):
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        code = 124
    fcntl.flock(lock, fcntl.LOCK_UN)
log = output.decode()
(rec / 'density-preserving-bins.stdout.txt').write_text(log)
receipt.update({
    'exit_status': code, 'elapsed_seconds': time.monotonic() - started,
    'source_sha256_after': hashlib.sha256(src.read_bytes()).hexdigest(),
    'lean_version': subprocess.check_output([lean, '--version'], text=True).strip(),
    'stdout': log,
    'axiom_reports': re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log),
})
receipt['passed'] = (code == 0 and not receipt['forbidden_tokens'] and
    receipt['source_sha256'] == receipt['source_sha256_after'] and
    len(receipt['axiom_reports']) == 3 and
    all(set(a.replace(' ', '').replace('\n', '').split(',')) <=
        {'propext', 'Classical.choice', 'Quot.sound'} for _, a in receipt['axiom_reports']))
(rec / 'density-preserving-bins.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(log, end='')
print(json.dumps({key: receipt[key] for key in
                  ['passed', 'queue_seconds', 'elapsed_seconds', 'exit_status']}), flush=True)
raise SystemExit(0 if receipt['passed'] else code or 1)
