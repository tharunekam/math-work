"""Audit the actual official-checker artifact for the exact A343387 finite step."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import stat
import zipfile

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'run-evidence/a343387-official'
S = 'd1ce5feac691bc05027cac9f436f42ef19c527b9'
W = '976ae2509975fd507dd7bb7a1e9e404aa06d4092'
ARCHIVE = '5cd343c4bff951f5378d93db513c4fe3733eca436a696b7a1fd468e357f9b2ed'
PROOF = 'c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40'
TARGET = 'oeis-a343387.R1.H1'
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
def read(p): return json.loads(p.read_text())
archive = (OUT / 'artifact.zip').read_bytes()
assert len(archive) == 17408 and sha(archive) == ARCHIVE
with zipfile.ZipFile(OUT / 'artifact.zip') as z:
    assert len(z.namelist()) == len(set(z.namelist()))
    assert z.testzip() is None
    for f in z.infolist():
        p = PurePosixPath(f.filename)
        assert not p.is_absolute() and '..' not in p.parts
        assert not stat.S_ISLNK(f.external_attr >> 16)
    z.extractall(OUT / 'hosted')
h = OUT / 'hosted'
checked = []
for line in (h / 'SHA256SUMS').read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    p = PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts
    assert sha((h / name).read_bytes()) == digest, name
    checked.append(name)
assert len(checked) == len(set(checked))
assert set(checked) == {f.relative_to(h).as_posix() for f in h.rglob('*') if f.is_file()} - {'SHA256SUMS'}
request = read(h / 'request.json')
assert (h / 'request.json').read_bytes() == (ROOT / 'a343387_verification/request.json').read_bytes()
assert request['source_commit'] == S and request['source_repository'] == 'tharunekam/open-math-agents'
assert request['target_id'] == TARGET and request['proof_path'] == 'proofs/' + TARGET + '.lean'
source = (h / 'source.lean').read_bytes()
assert source == (ROOT / 'a343387_finite/proof.lean').read_bytes()
assert sha(source) == request['proof_sha256'] == PROOF
assert blob(source) == request['proof_git_blob'] == '898bcb569f63deecf78acc8f0b36d67ced8046d0'
validation, provenance = read(h / 'validation.json'), read(h / 'provenance.json')
assert validation['source_commit'] == S and validation['owner_workflow_commit'] == W
assert validation['request_git_blob'] == '5d3c67b3a1dcad9d88f0919c7d3672381ac51ec2'
assert validation['request_sha256'] == sha((h / 'request.json').read_bytes())
assert validation['owner_driver_sha256'] == '98d2593cd7d6e03b5036b803bd1d9391995a308939f6660b5b3e44ff9e618da5'
assert validation['owner_workflow_sha256'] == '90cba0d3bbdda9167a5af0e3b1ff3a7927771ff3fe83c08a0be3a920972231ae'
assert provenance['request'] == request and provenance['workflow_commit'] == W
assert int(provenance['run_id']) == 46388473429 and int(provenance['run_attempt']) == 1
assert provenance['verification_key'] == validation['verification_key'] == '316998bf96179125abd38fa66f336045b4704c1e4328a21806bbe4d58f6d3257'
expected_checker = {'tools/check.sh':'566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6', 'tools/lint.py':'6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee', 'tools/oma_audit.lean':'a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c'}
assert provenance['checker_sha256'] == expected_checker
assert request['checker_commit'] == 'e191f84ed55c2358d609a1160837cbc1397e06bd'
assert request['checker_repository'] == 'tharunekam/open-math-agents'
assert request['formal_conjectures_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert request['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
environment = read(h / 'environment.json')
assert environment['packages'] == read(ROOT / 'run-evidence/graph27-success/hosted/environment-before.json')['packages']
assert 'version 4.33.1' in environment['versions']['lean']
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in environment['versions']['lean']
for name in ['lint-exit.json','checker-exit.json','build-invocation.json','proof-invocation.json']:
    assert read(h / name)['exit_code'] == 0, name
guard = 'example : _root_.OMA.R_oeis_a343387_R1.H1 := _root_.OMA.solution'
assert (h / 'guard.lean').read_text() == guard + '\n'
assert (h / 'compiled-submission.lean').read_bytes() == source + ('\n' + guard + '\n#print axioms OMA.solution\n').encode()
lint, verdict, result = (read(h / n) for n in ['lint.json','verdict.json','result.json'])
assert lint['target'] == 'OMA.R_oeis_a343387_R1.H1' and lint['theorem'] == 'OMA.solution'
assert lint['file'] == request['proof_path'] and lint['ok'] and not lint['errors']
assert all(verdict[k] == v for k,v in lint.items()) and verdict['verdict'] == 'accepted'
assert result['status'] == result['official_checker_verdict'] == 'accepted'
assert result['checker_exit_code'] == 0 and result['guard_bytes_verified']
log = (h / 'proof.log').read_text()
reports = re.findall(r"^'OMA\.solution' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)[ \t]*$", log, re.M)
assert len(reports) == 1
axioms = sorted({a.strip() for a in reports[0].split(',') if a.strip()})
assert set(axioms) <= {'propext','Classical.choice','Quot.sound'}
assert axioms == result['axioms'] == read(h / 'axioms.json')['axioms']
record = {'status':'actual_official_checker_accepted_and_independently_bound', 'repository':'tharunekam/open-math-agents', 'target_id':TARGET, 'proof_sha256':PROOF, 'source_commit_S':S, 'workflow_commit_W':W, 'run_id':46388473429, 'job_id':141744675050, 'artifact_id':15360759586, 'artifact_sha256':ARCHIVE, 'artifact_files_verified':len(checked), 'statement_guard':guard, 'axioms':axioms, 'checker_exit_code':0, 'proof_exit_code':0, 'catalogue_pr_accepted':False, 'parent_conjecture_closed':False}
(OUT / 'VERIFICATION_RECORD.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record,indent=2,sort_keys=True))
