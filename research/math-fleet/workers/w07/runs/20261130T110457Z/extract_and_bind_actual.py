"""Extract and bind the one requested clean-head artifact; never runs Lean or Git."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

ROOT = Path(__file__).resolve().parent
REPOSITORY = 'tharunekam/open-math-agents'
RUN = 46409463567
REQUEST = '8c4756b192fb9632ec9657a249bdf158d7caedd7'
SOURCE = 'b91192d2a0f46937d7fd362c64c38182b3ade1ad'
PROOF = 'ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a'
BLOB = 'a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea'
COMPILED = '3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d'
TARGET = 'Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1'
GUARD = 'example : _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1 := _root_.OMA.solution'
SUFFIX = ('\n' + GUARD + '\n#print axioms OMA.solution\n').encode()

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--zip', required=True)
parser.add_argument('--zip-sha256', required=True)
args = parser.parse_args()
archive = Path(args.zip).resolve()
assert archive.is_relative_to(ROOT), 'only the scoped downloaded artifact is accepted'
assert re.fullmatch('[0-9a-f]{64}', args.zip_sha256)
digest = lambda data: hashlib.sha256(data).hexdigest()
assert digest(archive.read_bytes()) == args.zip_sha256, 'ZIP differs from supplied API/tool digest'
output = ROOT / ('native-' + str(RUN)) / 'artifact'
assert not output.exists(), 'preserve any existing extraction'
members = {}
with zipfile.ZipFile(archive) as z:
    assert len(z.infolist()) <= 100 and sum(i.file_size for i in z.infolist()) <= 20_000_000
    seen = set()
    for item in z.infolist():
        path = PurePosixPath(item.filename)
        assert not path.is_absolute() and '..' not in path.parts and '\\' not in item.filename
        assert item.filename not in seen, 'duplicate ZIP member'
        seen.add(item.filename)
        assert not stat.S_ISLNK(item.external_attr >> 16), 'ZIP symlink rejected'
        if item.is_dir():
            continue
        data = z.read(item)
        data.decode('utf-8')
        members[item.filename] = data
assert 'SHA256SUMS' in members
checksums = {}
for line in members['SHA256SUMS'].decode().splitlines():
    match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
    assert match and match[2] not in checksums
    checksums[match[2]] = match[1]
assert set(checksums) == set(members) - {'SHA256SUMS'}, 'checksum coverage mismatch'
assert all(digest(members[name]) == expected for name, expected in checksums.items())
read = lambda name: json.loads(members[name])
request = read('request.json')
assert request['source_repository'] == REPOSITORY and request['source_commit'] == SOURCE
assert request['request_id'] == 'w07-erdos1052-replay-publication-' + REQUEST
assert request['target_id'] == TARGET and request['proof_path'] == 'proofs/' + TARGET + '.lean'
assert request['proof_sha256'] == PROOF and request['proof_git_blob'] == BLOB
source = members['source.lean']
assert digest(source) == PROOF and hashlib.sha1(b'blob ' + str(len(source)).encode() + b'\0' + source).hexdigest() == BLOB
assert members['compiled-submission.lean'] == source + SUFFIX
assert digest(members['compiled-submission.lean']) == COMPILED
assert members['guard.lean'] == (GUARD + '\n').encode()
provenance = read('provenance.json')
assert provenance['request'] == request and provenance['workflow_commit'] == REQUEST
assert str(provenance['run_id']) == str(RUN) and str(provenance['run_attempt']) == '1'
assert provenance['run_url'] == 'https://github.com/' + REPOSITORY + '/actions/runs/' + str(RUN)
validation = read('validation.json')
assert validation['helper_driver_sha256'] == 'a04e2da603e3c00ef2b2f126c2d9a849f86eff03a029aa90e675d43e84518043'
assert validation['helper_workflow_sha256'] == '0a5a9334fc9323444cf6fc535016564bfb41a8697f31a224f90c9ee7093c29f6'
assert validation['request_sha256'] == digest(members['request.json'])
assert set(validation['changed_paths']) == {'.github/workflows/math-fleet-w07-erdos1052-replay-verify.yml', 'research/math-fleet/workers/w07/verify_erdos1052_replay.py'}
result, helper = read('result.json'), read('helper-result.json')
assert result['status'] == 'accepted' and read('verdict.json')['verdict'] == 'accepted'
assert helper['status'] == 'kernel_checked' and helper['scope'] == 'w07_clean_publication_head_verification'
assert helper['proof_sha256'] == PROOF and helper['compiled_sha256'] == COMPILED and helper['guard_bytes_verified'] is True
assert len(result['axioms']) == 3 and set(result['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert helper['axioms'] == result['axioms']
for name in ['lint-exit.json', 'checker-exit.json', 'build-invocation.json', 'proof-invocation.json']:
    code = read(name)['exit_code']
    assert type(code) is int and code == 0, name
assert read('proof-invocation.json')['compiled_sha256'] == COMPILED
assert read('helper-check-environment.json')['credential_environment_forwarded'] is False
env = read('environment.json')
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in env['versions']['lean']
assert read('helper-environment.json')['environment_sha256'] == digest(members['environment.json'])
for name, data in members.items():
    dest = output / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
record = {'status':'PASS_PRIMARY_HEAD_AND_BYTES_BINDING', 'repository':REPOSITORY,
          'run_id':RUN, 'request_commit':REQUEST, 'source_commit':SOURCE,
          'zip_sha256':args.zip_sha256, 'zip_bytes':archive.stat().st_size,
          'artifact_files':len(members), 'checksum_entries':len(checksums),
          'proof_sha256':PROOF, 'compiled_sha256':COMPILED, 'axioms':result['axioms'],
          'verification_key':result['verification_key'],
          'independent_receipt_review_pending':True,
          'files':[{'path':name,'bytes':len(data),'sha256':digest(data)} for name,data in sorted(members.items())]}
(output.parent/'PRIMARY_NATIVE_BINDING.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in record.items() if k != 'files'},indent=2))
