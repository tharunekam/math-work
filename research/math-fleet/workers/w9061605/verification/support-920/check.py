"""Check the Vega16 support adapter and its real-weight theorem against the pinned core."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

base = Path.cwd()
formal = base / 'formal'
result = base / 'result' / 'support-920'
result.mkdir(parents=True, exist_ok=True)
env = os.environ | json.loads((base / 'support/runtime.json').read_bytes())['vars']
sources = json.loads(Path(__file__).with_name('sources.json').read_bytes())
checks = []

def run(module, compile_object=True):
    cmd = ['lean', '-j1']
    if compile_object:
        cmd.extend(['-o', module + '.olean'])
    cmd.append(module + '.lean')
    proc = subprocess.run(cmd, cwd=formal, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=2400)
    raw = proc.stdout
    (result / (module + '.log')).write_bytes(raw)
    print(module, proc.returncode, raw.decode(errors='replace'), flush=True)
    assert proc.returncode == 0 and not re.search(rb'sorryAx|declaration uses .sorry.|error:', raw)
    if compile_object:
        assert (formal / (module + '.olean')).stat().st_size > 0
    checks.append({'module': module, 'command': cmd, 'exit': proc.returncode, 'stdout_sha256': hashlib.sha256(raw).hexdigest()})
    return raw.decode()

for entry in sources:
    data = (base / 'candidate' / entry['path']).read_bytes()
    assert hashlib.sha256(data).hexdigest() == entry['sha256']
    name = entry['module']
    (formal / (name + '.lean')).write_bytes(data)
    run(name)

names = ['W160TenSupport.mask_of_support_hom', 'W160TenTables.preserves_edges', 'W160TenTables.mask_of_table']
probe = 'import TenSupportTable\n' + ''.join('#check ' + name + '\n#print axioms ' + name + '\n' for name in names)
(formal / 'FreshSupportReceipt.lean').write_text(probe)
text = run('FreshSupportReceipt', compile_object=False)
axioms = {}
for name in names:
    match = re.search(re.escape("'" + name + "' depends on axioms:") + r'\s*\[([^\]]+)\]', text)
    if match:
        axioms[name] = sorted(a.strip() for a in match.group(1).split(','))
    else:
        assert f"'{name}' does not depend on any axioms" in text, name
        axioms[name] = []
    assert set(axioms[name]) <= {'propext', 'Classical.choice', 'Quot.sound'}
(result / 'receipt.json').write_text(json.dumps({'checks': checks, 'axioms': axioms, 'sources': sources}, indent=2) + '\n')
