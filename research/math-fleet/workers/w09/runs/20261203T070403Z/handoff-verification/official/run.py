"""Run the unchanged official checker on the exact frozen registered proof.

The wrapper and dependency locks are unchanged. Blank 30-second gate timeouts
are retried; a checker verdict (including a rejection) is never hidden/retried.
"""
from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys,time
from monitor import run_monitored

here=Path(__file__).resolve().parent
workspace=here.parents[1]
runtime=workspace/'lean-runtime'
checker=runtime/'checker-handoff'
proof=checker/'proofs/mo-121687.lean'
expected='f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(proof)==expected
expected_head='e52182a778c99a4419f0a40fe568cee0e38751f5'
manifest_path=checker/'research/math-fleet/workers/w09/runs/20261203T070403Z/handoff-verification/effective-inputs.json'
manifest=json.loads(manifest_path.read_text())
def validate_inputs():
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=checker,text=True).strip()==expected_head
    found={}
    for path,meta in manifest['files'].items():
        p=checker/path
        assert p.stat().st_size==meta['bytes']
        assert digest(p)==meta['sha256'], path
        if path not in manifest['materialized_inputs']:
            b=subprocess.check_output(['git','show',expected_head+':'+path],cwd=checker)
            assert b==p.read_bytes(), path
        found[path]=digest(p)
    return found
before_inputs=validate_inputs()
verdict=here/'verdict.json'
assert not verdict.exists(), 'Preserve and inspect existing verdict before any rerun'
git=lambda d,*args:subprocess.check_output(['git',*args],cwd=d,text=True).strip()
inputs={
    'proof_sha256':expected,'proof_bytes':proof.stat().st_size,
    'target':'OMA.S_mo_121687.main','guard':'theorem OMA.solution : type_of% @OMA.S_mo_121687.main',
    'artifact_head_sha':git(checker,'rev-parse','HEAD'),
    'source_repository':'tharunekam/math-work',
    'source_branch':'research/math-fleet/w09',
    'canonical_checker_revision':'44a1159e8f69cbc6cfe55a29d78b653311f39c25',
    'effective_input_sha256_before':before_inputs,
    'input_manifest_sha256':digest(manifest_path),
    'materialized_inputs':manifest['materialized_inputs'],
    'runner_sha256':digest(Path(__file__)),
    'formal_conjectures':git(runtime/'formal','rev-parse','HEAD'),
    'checker_sha256':digest(checker/'tools/check.sh'),
    'lint_sha256':digest(checker/'tools/lint.py'),
    'runtime_wrapper_sha256':digest(runtime/'run'),
    'passive_monitor_sha256':digest(here/'monitor.py'),
    'catalog_sha256':digest(checker/'data/catalog.json'),
    'lean_toolchain':(runtime/'formal/lean-toolchain').read_text().strip(),
    'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(here/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
cmd=[str(runtime/'run'),'bash','tools/check.sh','proofs/mo-121687.lean',str(verdict)]
start=time.monotonic();attempts=[]
while True:
    tick=time.monotonic()
    print('OFFICIAL_CHECK_ATTEMPT',datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
    p=run_monitored(cmd,checker,here,len(attempts)+1)
    elapsed=time.monotonic()-tick
    attempts.append({'exit_code':p.returncode,'elapsed_s':round(elapsed,3),
                     'stdout_bytes':len(p.stdout),'stderr_bytes':len(p.stderr),
                     'verdict_exists':verdict.exists()})
    (here/'attempts.json').write_text(json.dumps(attempts,indent=2)+'\n')
    if p.returncode==1 and elapsed>=29 and not p.stdout and not p.stderr and not verdict.exists():
        print('Official runtime lock busy; no checker verdict produced. Retrying gate.',flush=True)
        continue
    break
log=p.stdout+p.stderr
(here/'run.log').write_bytes(log)
assert digest(proof)==expected, 'Source changed during verification'
after_inputs=validate_inputs()
assert before_inputs==after_inputs
receipt={**inputs,'exit_code':p.returncode,'elapsed_s':round(time.monotonic()-start,3),
         'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
         'attempts':len(attempts),'command':cmd,'log_sha256':hashlib.sha256(log).hexdigest(),
         'verdict_exists':verdict.exists(),'effective_input_sha256_after':after_inputs}
if verdict.exists():
    receipt['verdict_sha256']=digest(verdict)
    result=json.loads(verdict.read_text())
    receipt['verdict']=result.get('verdict');receipt['reason']=result.get('reason')
(here/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(log.decode(errors='replace'),flush=True)
print(json.dumps(receipt),flush=True)
if verdict.exists():print(verdict.read_text(),flush=True)
sys.exit(p.returncode)
