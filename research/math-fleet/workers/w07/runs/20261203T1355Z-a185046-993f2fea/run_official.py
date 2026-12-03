import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import time

ROOT = Path('/workspace/scratch/993f2fea07fd')
RUN = ROOT / 'own-lane/a185046-resume-20261203T1355Z'
CHECKER = RUN / 'checker'
TARGET = 'proofs/oeis-a185046.R2.H1.lean'
EXPECTED = '4535598237ea1a2218f49ce1f3cd975b31838bd7a303688f2cd63e8b57b9cb0e'
UPSTREAM = '6e07f57fbfe2379da50759c5fb09b7f07f95d020'

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

source = (RUN / 'candidate-v2.lean').read_bytes()
assert hashlib.sha256(source).hexdigest() == EXPECTED
CHECKER.mkdir(exist_ok=True)
shutil.copytree(ROOT / 'lean-env/oma/tools', CHECKER / 'tools', dirs_exist_ok=True)
(CHECKER / 'data').mkdir(exist_ok=True)
shutil.copyfile(ROOT / 'lean-env/oma/data/catalog.json', CHECKER / 'data/catalog.json')
for path in ['reductions/oeis-a185046.R2.lean', 'statements/oeis-a185046.lean']:
    raw = subprocess.check_output(['git', '-C', str(ROOT / 'publish-oma'), 'show', UPSTREAM + ':' + path])
    dest = CHECKER / path
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(raw)
(CHECKER / 'proofs').mkdir(exist_ok=True)
(CHECKER / TARGET).write_bytes(source)
guard = json.loads((RUN / 'source-guard.json').read_text())
for path, entry in guard['inputs'].items():
    raw = (CHECKER / path).read_bytes()
    oid = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    assert oid == entry['upstream_git_blob'], (path, oid)

env = os.environ.copy()
env['OMA_FC'] = str(ROOT / 'lean-env/fc')
env['PATH'] = str(ROOT / 'lean-env/lean-4.33.1-linux/bin') + ':' + env['PATH']
env['MATHLIB_CACHE_DIR'] = str(ROOT / 'lean-env/download-cache')
env['MATHLIB_NO_CACHE_ON_UPDATE'] = '1'
env.pop('OMA_FC_TEMPLATE', None)
env.pop('OMA_FC_SHARED_SOURCES', None)
env.pop('OMA_CHECK_GIT_SOURCE', None)

verdict = RUN / 'official-verdict.json'
command = ['flock', '-x', '-w', '60', '-E', '75', str(ROOT / 'lean-env/runtime.lock'),
           'bash', 'tools/check.sh', TARGET, str(verdict)]
receipt = {'started_utc': utc(), 'state': 'running', 'command': command,
           'cwd': str(CHECKER), 'target': 'OMA.R_oeis_a185046_R2.H1',
           'source_sha256': EXPECTED, 'source_bytes': len(source),
           'upstream_main': UPSTREAM, 'official_checker_modified': False,
           'source_guard': 'source-guard.json',
           'worker_generation': 17, 'target_generation': 2,
           'run_id': 'codex-w07-993f2fea-20261203T1355Z-a185046-recover'}
(RUN / 'official-command-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'started_utc': receipt['started_utc'], 'source_sha256': EXPECTED, 'official_checker_modified': False}), flush=True)
start = time.monotonic()
with (RUN / 'official-stdout.log').open('wb') as out, (RUN / 'official-stderr.log').open('wb') as err:
    result = subprocess.run(command, cwd=CHECKER, env=env, stdout=out, stderr=err)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
(RUN / 'official-resources.json').write_text(json.dumps({
    'scope': 'Cumulative terminated children of the check runner',
    'max_rss_kib': usage.ru_maxrss, 'user_seconds': usage.ru_utime,
    'system_seconds': usage.ru_stime}, indent=2) + '\n')
receipt.update(state='completed', completed_utc=utc(), exit_code=result.returncode,
               elapsed_seconds=round(time.monotonic() - start, 3), verdict_present=verdict.exists())
if verdict.exists():
    raw = verdict.read_bytes()
    receipt['verdict_sha256'] = hashlib.sha256(raw).hexdigest()
    try:
        v = json.loads(raw)
        receipt['verdict'] = v.get('verdict')
        receipt['reason'] = v.get('reason')
    except (ValueError, UnicodeDecodeError):
        receipt['verdict_parse_error'] = True
(RUN / 'official-command-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2), flush=True)
