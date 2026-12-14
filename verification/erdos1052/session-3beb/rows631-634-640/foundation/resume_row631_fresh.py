"""Continue the already successful explicit gate; normalize pp.all universe suffixes."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

WORK = Path('/workspace/scratch/67c9953d4cb1')
REPO = WORK / 'e1052'
RUNTIME = WORK / 'e1052-runtime'
EVIDENCE = Path(__file__).resolve().parent / 'row631-independent-v1'
sys.path.insert(0, str(RUNTIME))
from bounded_lean import run, SDK

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

report_path = EVIDENCE / 'review.json'
report = json.loads(report_path.read_text())
interrupted_path = EVIDENCE / 'review-interrupted-after-explicit.json'
with interrupted_path.open('x') as f:
    f.write(report_path.read_text())

def identity_check():
    for item in report['source_object_snapshot']:
        assert digest(REPO / item['path']) == item['source_sha256'], item['path']
        assert digest(item['olean_path']) == item['olean_sha256'], item['olean_path']
    for item in report['foundation_snapshot']:
        assert digest(item['source_path']) == item['source_sha256'], item['source_path']
        assert digest(item['olean_path']) == item['olean_sha256'], item['olean_path']
    assert digest(REPO / report['guard_source']) == report['guard_sha256']
    for tool, expected in report['tool_sha256'].items():
        assert digest(SDK / 'bin' / tool) == expected, tool

identity_check()
receipt = json.loads((EVIDENCE / 'explicit-contracts.receipt.json').read_text())
assert receipt['exit_code'] == 0 and receipt['stopped_by'] is None
for stream in ['stdout', 'stderr']:
    assert digest(receipt[stream + '_path']) == receipt[stream + '_sha256']
assert receipt['stderr_bytes'] == 0
stdout = Path(receipt['stdout_path']).read_text()
parsed = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", stdout, re.MULTILINE)
expected_names = ['E1052H3Ced9.Remaining.Ordinary9749.' + n
                  for n in ['position', 'accepted', 'closed']]
assert [n for n, _ in parsed] == expected_names, parsed
axioms = {}
for name, raw in parsed:
    names = [re.sub(r'\.\{[^}]*\}', '', s.strip()) for s in raw.split(',') if s.strip()]
    assert set(names) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, raw)
    axioms[name] = {'raw_pp_all': raw, 'normalized_constants': names}
report['axioms'] = axioms
report['parser_resume'] = {
    'timestamp': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reason': 'The pp.all axiom output includes universe suffixes. The successful Lean receipt is reused unchanged; only parser normalization removes .{...} from constant names.',
    'script_sha256': digest(__file__),
    'no_lean_rerun_for_explicit_contracts': True,
}
report['status'] = 'EXPLICIT_CONTRACTS_PASSED_FRESH_KERNEL_PENDING'
report_path.write_text(json.dumps(report, indent=2) + '\n')
result = run([str(SDK / 'bin/leanchecker'), '--fresh', '-v',
              'lemmas.E1052Session3beb.Row631.Assembly'], REPO, EVIDENCE / 'fresh-kernel')
report['phases'].append(result)
identity_check()
report['post_check_identity_matches'] = True
report['finished_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
report['status'] = ('ACCEPTED_EXACT_CONTRACTS_ALLOWED_AXIOMS_FRESH_KERNEL'
                    if result['exit_code'] == 0 else 'FRESH_KERNEL_GATE_FAILED')
report_path.write_text(json.dumps(report, indent=2) + '\n')
print(report['status'], flush=True)
