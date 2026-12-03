from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[2]
prior = here.parent / 'general-expansion/checkpoint-a2584f88d87c'
prereq = (prior / 'Focused.lean').read_bytes()
assert sha256(prereq).hexdigest() == '034920d31e40e041096dd5c774e9d479a6485b25be90467df7d99c590c0312f2'
helper = (here / 'Dense.lean').read_bytes()
head, body = helper.split(b'\n', 1)
assert head == b'import GeneralExpansion'
focus = here / 'Focused.lean'
focus.write_bytes(prereq.split(b'#print axioms')[0] + body +
                  b'\n#print axioms W01MO364725.Dense.exists_free_coface\n' +
                  b'#print axioms W01MO364725.Dense.complete_of_few_missing\n' +
                  b'#print axioms W01MO364725.Dense.dense_extension\n')
cmd = [str(root / 'lean-runtime/run-v2'), 'lean', '-DautoImplicit=false',
       '-DrelaxedAutoImplicit=false', str(focus)]
result = subprocess.run(cmd, cwd=root, capture_output=True, timeout=180)
log = result.stdout + result.stderr
(here / 'focused.log').write_bytes(log)
(here / 'focused.exit').write_text(str(result.returncode) + '\n')
print(log.decode(), end='')
if result.returncode == 0:
    receipt = {'verified_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'local strict Lean kernel check against actual byte-copied bodies and pinned general expansion helper',
               'statement_git_blob': '94f33fe0d27ee2528a59907c08ccc93217e8ae62',
               'R1_sha256': 'b35548f0c8207da0ea1f1625ac87b0a3c8f33412adbfb8f28dc803c7e04ffbf8',
               'general_expansion_sha256': 'a2584f88d87c15c239da69cc071317822b1b9333cf667b4307e97a87763f0631',
               'source_sha256': sha256(helper).hexdigest(), 'focused_sha256': sha256(focus.read_bytes()).hexdigest(),
               'exit': 0, 'command': cmd, 'audit': log.decode().splitlines()}
    (here / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
raise SystemExit(result.returncode)
