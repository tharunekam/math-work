"""Complete the evidence for the three exact integer helper statements."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import secrets
import subprocess

root = Path(__file__).resolve().parents[2]
folder = Path(__file__).resolve().parent
source = folder / 'AlternatePrimePattern.lean'
lean = root / 'research-runtime/lean-4.33.1-linux/bin/lean'
names = ['alternate_prime_numerator', 'odd_even_separation', 'rational_spine_step']
full_names = ['Erdos50Research.Positive.' + name for name in names]
marker = 'W28_ALGEBRA_' + secrets.token_hex(16)
guard = '''
example (u v w : Int) :
    v * (u - 1) * (w - 1) - u * w * (v - 1) =
      w * (u - v) - v * (u - 1) :=
  _root_.Erdos50Research.Positive.alternate_prime_numerator u v w
example (u v : Int) :
    2 * u + 1 ≤ 2 * v - 1 ∨ 2 * v + 1 ≤ 2 * u + 1 :=
  _root_.Erdos50Research.Positive.odd_even_separation u v
example (u v : Int) (eqn : (u + 1) * (v - 1) = u * v + 1) :
    v = u + 2 := _root_.Erdos50Research.Positive.rational_spine_step u v eqn
'''
guard += '#print "' + marker + '"\n'
guard += ''.join('#print axioms _root_.' + name + '\n' for name in full_names)
raw = source.read_bytes()
guarded = raw + guard.encode()
command = [str(lean), '--json', '--stdin']
version = subprocess.check_output([str(lean), '--version'], text=True).strip()
assert 'version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
result = subprocess.run(command, input=guarded, capture_output=True, timeout=60)
stdout = result.stdout.decode()
messages = [json.loads(line) for line in stdout.splitlines() if line.strip()]
assert result.returncode == 0 and not any(m.get('severity') == 'error' for m in messages), stdout
marker_lines = [i for i, m in enumerate(messages) if m.get('data') == marker]
assert len(marker_lines) == 1
audit = messages[marker_lines[0] + 1:]
assert len(audit) == 3
axioms = []
for name, msg in zip(full_names, audit):
    assert msg['fileName'] == '<stdin>' and msg['severity'] == 'information'
    match = re.fullmatch(re.escape("'" + name + "' depends on axioms: [") + r'([^\]]*)\]', msg['data'])
    assert match, msg
    allowed = [term.strip() for term in match[1].split(',')]
    assert set(allowed) <= {'propext', 'Classical.choice', 'Quot.sound'}
    axioms.append({'declaration': name, 'axioms': allowed})
assert raw == source.read_bytes()
receipt = {
    'status': 'standalone_pinned_kernel_check',
    'observed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'compiler': version, 'source': str(source.relative_to(root)),
    'source_sha256': hashlib.sha256(raw).hexdigest(),
    'compiler_binary_sha256': hashlib.sha256(lean.read_bytes()).hexdigest(),
    'command': command, 'cwd': str(root), 'guard_and_audit_suffix': guard,
    'guarded_source_sha256': hashlib.sha256(guarded).hexdigest(),
    'exit_code': result.returncode, 'stdout': stdout, 'stderr': result.stderr.decode(),
    'axiom_audits': axioms, 'official_root_verdict': None,
    'scope': 'Only the three independently guarded integer helper statements. No analytic construction, probability estimate, or full Erdos50 root was checked.'
}
(folder / 'algebra-kernel-receipt.json').write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({k: receipt[k] for k in ('status', 'source_sha256', 'exit_code', 'official_root_verdict')}))
