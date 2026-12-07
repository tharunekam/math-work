"""Capture exact diagnostics and the official kernel receipt for the new reduction."""
from datetime import datetime, timezone
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
wrapper = root.parent / 'pinned-lean/lean.py'
compiler = root.parent / 'pinned-lean/toolchain/bin/lean'

def blob(path):
    data = path.read_bytes()
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

records = []
for name in ['second_order_check.py', 'two_active_check.py']:
    command = [sys.executable, str(root / name)]
    result = subprocess.run(command, capture_output=True, text=True)
    assert result.returncode == 0 and not result.stderr
    records.append(dict(command=command, source_git_blob=blob(root / name),
                        stdout=result.stdout, stderr=result.stderr, exit_status=result.returncode))
(root / 'second-order-native-receipt.json').write_text(json.dumps(records, indent=2) + '\n')

environment = dict(os.environ, LEAN_MIN_IMPORTS='Init.Omega,Init.Data.Int.Lemmas')
prefix = [sys.executable, str(wrapper)]
version = subprocess.run(prefix + ['--version'], env=environment,
                         capture_output=True, text=True, check=True).stdout.strip()
revision = subprocess.run(prefix + ['--githash'], env=environment,
                          capture_output=True, text=True, check=True).stdout.strip()
assert revision == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
source = root / 'TwoActiveArithmetic.lean'
command = prefix + ['-j', '1', str(source)]
started = datetime.now(timezone.utc).isoformat()
result = subprocess.run(command, env=environment, capture_output=True, text=True)
receipt = dict(source_git_blob=blob(source), lean_version=version, lean_git=revision,
               compiler_sha256=sha256(compiler.read_bytes()).hexdigest(),
               wrapper_git_blob=blob(wrapper), command=command,
               LEAN_MIN_IMPORTS=environment['LEAN_MIN_IMPORTS'],
               started_at=started, finished_at=datetime.now(timezone.utc).isoformat(),
               stdout=result.stdout, stderr=result.stderr, exit_status=result.returncode)
(root / 'two-active-kernel-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
assert result.returncode == 0 and not result.stderr
assert 'warning:' not in result.stdout and 'error:' not in result.stdout
assert result.stdout.count('depends on axioms:') == 3
names = ['SECOND_ORDER.md', 'TWO_ACTIVE.md', 'second_order_check.py', 'two_active_check.py',
         'TwoActiveArithmetic.lean', 'second-order-native-receipt.json',
         'two-active-kernel-receipt.json', 'seal_second_order.py']
packet = [dict(path=name, local=str((root / name).relative_to(Path.cwd())), sha=blob(root / name))
          for name in names]
(root / 'second-order-packet.json').write_text(json.dumps(packet, indent=2) + '\n')
print(json.dumps(dict(packet=blob(root / 'second-order-packet.json'),
                      kernel_receipt=blob(root / 'two-active-kernel-receipt.json'),
                      native_receipt=blob(root / 'second-order-native-receipt.json'),
                      lean_source=blob(source)), sort_keys=True), flush=True)
