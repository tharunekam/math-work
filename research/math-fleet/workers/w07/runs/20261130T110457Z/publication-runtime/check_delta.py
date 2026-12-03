"""Focused changed-contract checks using the already reviewed synthetic harness."""
import hashlib, io, json, unittest
from pathlib import Path

ROOT = Path('/workspace/scratch/00e2c33e8678')
HERE = Path(__file__).resolve().parent
OLD = ROOT / 'w03-helper-review/w07-replay-failure-46382073872/native-replay-candidate'
DRIVER = HERE / 'research/math-fleet/workers/w07/verify_erdos1052_replay.py'
WORKFLOW = HERE / '.github/workflows/math-fleet-w07-erdos1052-replay-verify.yml'
old_driver = OLD / 'research/math-fleet/workers/w03/replay-verification/verify_erdos1052_replay_helper.py'
old_workflow = OLD / '.github/workflows/math-fleet-w03-erdos1052-replay-helper.yml'
assert hashlib.sha256(old_driver.read_bytes()).hexdigest() == 'ce5f55ec366ad18b2d5436c97d2c66efe9624dc1dec923e97f3bbac63224fefe'
assert hashlib.sha256(old_workflow.read_bytes()).hexdigest() == 'bd655575f30d0c2c959faaefdff1375a76701928cd2721aba254a5ad71c7e960'
expected = old_driver.read_text()
for a,b in [
 ('One reviewed w03 helper check through the unchanged pinned official checker.', 'One reviewed w07 clean-publication-head check through the unchanged pinned official checker.'),
 ('refs/heads/research/math-fleet/w03','refs/heads/research/math-fleet/w07'),
 ('.github/workflows/math-fleet-w03-erdos1052-replay-helper.yml','.github/workflows/math-fleet-w07-erdos1052-replay-verify.yml'),
 ('research/math-fleet/workers/w03/replay-verification/verify_erdos1052_replay_helper.py','research/math-fleet/workers/w07/verify_erdos1052_replay.py'),
 ('449ed3ebf58eaf5707718023031939a2887cfb79','b91192d2a0f46937d7fd362c64c38182b3ade1ad'),
 ('w03-erdos1052-replay-helper-','w07-erdos1052-replay-publication-'),
 ('w03_complementary_verification_of_w07_repair','w07_clean_publication_head_verification')]:
    expected = expected.replace(a,b)
assert DRIVER.read_text() == expected, 'runtime function delta exceeds the fixed contract replacements'
old_cache = next(x.strip() for x in (HERE/'inputs/original_w07_workflow.yml').read_text().splitlines() if 'key: math-fleet-v1-' in x)
assert next(x.strip() for x in WORKFLOW.read_text().splitlines() if 'key: math-fleet-v1-' in x) == old_cache
harness = OLD / 'test_replay_adapter.py'
text = harness.read_text()
text = text.replace('DRIVER = PACKET / "research/math-fleet/workers/w03/replay-verification/verify_erdos1052_replay_helper.py"', 'DRIVER = Path(' + repr(str(DRIVER)) + ')')
text = text.replace('WORKFLOW = PACKET / ".github/workflows/math-fleet-w03-erdos1052-replay-helper.yml"', 'WORKFLOW = Path(' + repr(str(WORKFLOW)) + ')')
text = text.replace('"GITHUB_REF": "refs/heads/research/math-fleet/w03"', '"GITHUB_REF": "refs/heads/research/math-fleet/w07"')
text = text.replace('("GITHUB_REF", "refs/heads/research/math-fleet/w07")', '("GITHUB_REF", "refs/heads/research/math-fleet/w03")')
namespace = {'__name__':'reused_harness', '__file__':str(harness)}
exec(compile(text, str(harness), 'exec'), namespace)
names = ['test_fixed_source_guard_and_verifier', 'test_valid_request_and_complete_synthetic_evidence',
         'test_wrong_scope', 'test_source_snapshot_and_request_binding']
log = io.StringIO()
result = unittest.TextTestRunner(stream=log, verbosity=2).run(unittest.TestSuite(namespace['AdapterTests'](n) for n in names))
record = {'status':'PASS' if result.wasSuccessful() else 'FAIL', 'test_methods':names,
          'driver_exact_replacement_delta':True, 'existing_w07_cache_key_preserved':True,
          'scope':'synthetic changed-contract gates only; no Lean, network, or native verdict',
          'source_commit':'b91192d2a0f46937d7fd362c64c38182b3ade1ad',
          'driver_sha256':hashlib.sha256(DRIVER.read_bytes()).hexdigest(),
          'workflow_sha256':hashlib.sha256(WORKFLOW.read_bytes()).hexdigest(),
          'original_harness_sha256':hashlib.sha256(harness.read_bytes()).hexdigest(),
          'test_log':log.getvalue()}
(HERE/'DELTA_CHECK_RESULT.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record,indent=2))
raise SystemExit(0 if result.wasSuccessful() else 1)
