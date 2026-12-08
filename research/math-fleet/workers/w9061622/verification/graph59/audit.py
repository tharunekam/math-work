"""Check unchanged worker source against the immutable GitHub-hosted run."""
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile
root = Path(__file__).resolve().parent
metadata = json.loads((root / 'latest-metadata.json').read_text())
path = root / '15936813039' / 'authentic.zip'
digest = lambda data: hashlib.sha256(data).hexdigest()
assert digest(path.read_bytes()) == metadata['artifact_digest'].removeprefix('sha256:')
with ZipFile(path) as archive:
    modules = json.loads(archive.read('modules.json'))
    record = next(r for r in modules if r['module'] == 'Graph59')
    assert record['exit_code'] == 0 and record['passed'] is True
    assert record['axioms'] == ['Classical.choice', 'Quot.sound', 'propext']
    assert record['declarations'] == ['Ramsey552.Graph59.impossible']
    assert digest((root / 'current-Graph59.lean').read_bytes()) == record['sha256']
    failures = [r['module'] for r in modules if not r['passed']]
    assert failures == ['EndpointUpperMathlib']
    print(json.dumps({'url':'https://github.com/tharunekam/math-work/actions/runs/47523821096/job/145685748633','run_head':'a83705b3e445e3305686c760e319911a2e26e2e7','recovered_source_head':'b5edec9482d89d10e85eec5fe331bc15922c546c','artifact_sha256':digest(path.read_bytes()), 'runtime':archive.read('lean-version.txt').decode().strip(),'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','module':record,'compiler_stdout':archive.read('Graph59.log').decode().strip(),'total_modules':len(modules),'unrelated_failures':failures}, indent=2))
