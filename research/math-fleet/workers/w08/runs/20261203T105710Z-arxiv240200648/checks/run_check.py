import hashlib
import json
import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from time import monotonic

workspace = Path(__file__).resolve().parent
repo = workspace / 'submission'
evidence = workspace / 'evidence'
attempt = evidence / sys.argv[1]
attempt.mkdir(exist_ok=False)
runtime = Path('/workspace/scratch/993f2fea07fd/lean-env')
lock = Path('/workspace/scratch/993f2fea07fd/fleet/research/math-fleet/tools/runtime_lock.sh')
command = [
    'bash', str(lock), 'exclusive', str(runtime), '--', 'bash', '-c',
    'set -euo pipefail\n. "$1/env.sh"\nunset OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE\n'
    'cd "$2"\nbash tools/check.sh proofs/arxiv-2402.00648.lean "$3/verdict.json"',
    'bash', str(runtime), str(repo), str(attempt)
]
def git(directory, *args):
    return subprocess.check_output(['git','-C',str(directory),*args],text=True).strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def iso():
    return datetime.now(timezone.utc).isoformat()

proof = repo / 'proofs/arxiv-2402.00648.lean'
statement = repo / 'statements/arxiv-2402.00648.lean'
data = {
    'started_utc':iso(),'cwd':str(repo),'command':command,'exclusive_lock':str(lock),
    'target':'arxiv-2402.00648','canonical_base':git(repo,'rev-parse','HEAD^'),
    'submitted_head':git(repo,'rev-parse','HEAD'),'tools_tree':git(repo,'rev-parse','HEAD:tools'),
    'checker_blob':git(repo,'rev-parse','HEAD:tools/check.sh'),'checker_sha256':sha(repo/'tools/check.sh'),
    'proof_sha256':sha(proof),'proof_blob':git(repo,'rev-parse','HEAD:proofs/arxiv-2402.00648.lean'),
    'statement_sha256':sha(statement),'statement_blob':git(repo,'rev-parse','HEAD:statements/arxiv-2402.00648.lean'),
    'fc_commit':git(runtime/'fc','rev-parse','HEAD'),
    'mathlib_commit':git(runtime/'fc/.lake/packages/mathlib','rev-parse','HEAD'),
    'lean_toolchain':(runtime/'fc/lean-toolchain').read_text().strip(),
    'changed_paths':git(repo,'diff','--name-status','HEAD^','HEAD').splitlines(),
    'worktree_status':git(repo,'status','--porcelain=v1')
}
(attempt/'command.json').write_text(json.dumps(data,indent=2)+'\n')
print('Starting',attempt,flush=True)
start=monotonic()
with (attempt/'check.log').open('wb') as log:
    result = subprocess.run(command,stdout=log,stderr=subprocess.STDOUT)
data.update({'ended_utc':iso(),'elapsed_seconds':round(monotonic()-start,2),'exit_code':result.returncode,
             'observed_verdict':(json.loads((attempt/'verdict.json').read_text()).get('verdict')
                                 if (attempt/'verdict.json').exists() else None)})
(attempt/'execution.json').write_text(json.dumps(data,indent=2)+'\n')
print(data['exit_code'],data['observed_verdict'],flush=True)
sys.exit(result.returncode)
