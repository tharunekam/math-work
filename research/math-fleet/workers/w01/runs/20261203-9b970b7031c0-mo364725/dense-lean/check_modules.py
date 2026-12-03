"""Check the local source modules verbatim under an ephemeral Lean search path."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[2]
prior = here.parent / 'general-expansion/checkpoint-a2584f88d87c'
if '--inside' in sys.argv:
    build = Path('/tmp/dense-lean')
    build.mkdir()
    focus = (prior / 'Focused.lean').read_bytes()
    assert sha256(focus).hexdigest() == '034920d31e40e041096dd5c774e9d479a6485b25be90467df7d99c590c0312f2'
    prefix = focus.split(b'namespace W01MO364725.GeneralExpansion')[0]
    statement, reduction = prefix.split(b'namespace OMA.R_mo_364725_R1', 1)
    (build / 'OMAStatements').mkdir()
    (build / 'OMAReductions').mkdir()
    (build / 'OMAStatements/S_mo_364725.lean').write_bytes(statement)
    (build / 'OMAReductions/R_mo_364725_R1.lean').write_bytes(
        b'import OMAStatements.S_mo_364725\n\nnamespace OMA.R_mo_364725_R1' + reduction)
    shutil.copyfile(prior / 'GeneralExpansion.lean', build / 'GeneralExpansion.lean')
    shutil.copyfile(here / 'Dense.lean', build / 'Dense.lean')
    (build / 'Audit.lean').write_text(
        'import Dense\n#print axioms W01MO364725.Dense.dense_extension\n')
    env = dict(os.environ, LEAN_PATH=str(build) + ':' + os.environ['LEAN_PATH'])
    for stem in ('OMAStatements/S_mo_364725', 'OMAReductions/R_mo_364725_R1',
                 'GeneralExpansion', 'Dense', 'Audit'):
        subprocess.run(['lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                        '-o', stem+'.olean', stem+'.lean'], env=env, cwd=build, check=True)
    sys.exit(0)

cmd = [str(root / 'lean-runtime/run-v2'), sys.executable, str(Path(__file__).resolve()), '--inside']
res = subprocess.run(cmd, cwd=root, capture_output=True, timeout=180)
log = res.stdout + res.stderr
(here / 'modules.log').write_bytes(log)
print(log.decode(), end='')
if res.returncode == 0:
    assert log.decode().strip() == "'W01MO364725.Dense.dense_extension' depends on axioms: [propext, Classical.choice, Quot.sound]"
    receipt = {'verified_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'strict separate-module compilation of exact GeneralExpansion.lean and Dense.lean; pinned definitions and prerequisite theorem bodies in separate focused modules; no hosted verdict',
               'command': cmd, 'exit': 0, 'assumptions': log.decode().splitlines(),
               'source_sha256': sha256((here / 'Dense.lean').read_bytes()).hexdigest(),
               'prerequisite_sha256': sha256((prior / 'GeneralExpansion.lean').read_bytes()).hexdigest()}
    (here / 'modules-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
sys.exit(res.returncode)
