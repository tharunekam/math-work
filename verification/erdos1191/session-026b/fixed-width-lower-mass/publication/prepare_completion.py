#!/usr/bin/env python3
"""Prepare only the owned finite completion and complete original evidence."""
from pathlib import Path
import datetime as dt
import hashlib
import json
import subprocess

ROOT = Path('/workspace/scratch/448e01ac7b0a')
REPO = ROOT / 'math-work'
LOCAL = ROOT / 'e1191-026b/fixed-width'
PREFIX = 'verification/erdos1191/session-026b/fixed-width-lower-mass/'
SESSION = 'sess-20261214-0607-026b'
ACTIVATION = 'f9916f8a4688391e99720d9ec7fd40a605ecc959'
SCOPE = 'fixed_width_low_annular_lower_mass_026b'

def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def dump(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'

base = git('rev-parse', 'HEAD').decode().strip()
assert base == ACTIVATION, 'Refresh and explicitly preserve any intervening peer commit.'
assert not git('status', '--porcelain'), 'Native worktree must be clean.'
assert git('rev-parse', 'FETCH_HEAD').decode().strip() == base
claim_raw = git('show', base + ':' + PREFIX + 'claim.json')
claim = json.loads(claim_raw)
assert claim['scope_id'] == SCOPE and claim['session_id'] == SESSION
assert claim['status'] == 'CLAIMED'
actual = LOCAL / 'actual/run-49279350710-1'
review_file = LOCAL / 'review/actual-result-peer-review.json'
review = json.loads(review_file.read_text())
assert sha(review_file.read_bytes()) == 'b48e49c5d1bf05c326bc450be5ad5e01a4d84b291feab36823a4b0ce479a28cd'
assert review['status'] == 'ACTUAL_SOURCE_BOUND_E1191_FIXED_WIDTH_REVIEW_PASS'
assert review['parent_can_complete_exact_owned_scope'] is True
assert review['checks_passed'] == 1115 and review['blocking_findings'] == []
assert review['claim_scope'] == SCOPE and review['activation'] == ACTIVATION
auth = json.loads((actual / 'authentication.json').read_text())
invocation = json.loads((actual / 'authentication-invocation.json').read_text())
assert auth['status'] == 'AUTHENTICATED_COMPLETE_RESEARCH_GATE'
assert invocation['exit_code'] == 0 and '--require-pass' in invocation['argv']
assert not (actual / 'authentication.stderr').read_bytes()
assert sha((actual / 'authentication.json').read_bytes()) == review['actual_reader_report']['sha256']
assert auth['source_commit'] == ACTIVATION
zip_raw = (actual / 'artifact.zip').read_bytes()
assert (len(zip_raw), sha(zip_raw), blob(zip_raw)) == (
    3107662, '3ce793b66179bb0de44b3a8092f54c9531ab08c744d91e2c8af188cccf95d3a0',
    '7546fd67edc40077191b206b45afa4ca060f42d5')
record = json.loads((LOCAL / 'publication/native-completion-draft.json').read_text())
assert record['zip_members'] == 192 and record['modules'] == 12
utc = dt.datetime.now(dt.timezone.utc).isoformat()
record.update(schema='e1191-fixed-width-native-completion-v1', status='PROVED_RELEASED',
              completed_utc=utc, released_utc=utc, independent_actual_review={
                  'path': 'review/actual-result-peer-review.json',
                  'bytes': len(review_file.read_bytes()), 'sha256': sha(review_file.read_bytes()),
                  'checks_passed': review['checks_passed'], 'blocking_findings': []},
              remaining_owned_claims=[], source_repairs_required=False)
claim.update(status='PROVED_RELEASED', released_utc=utc, completed_utc=utc,
             proof_obligations_remaining=0, source_sorry_count=0,
             verification='AUTHENTICATED_COMPLETE_RESEARCH_GATE',
             lean_executed=True, native_activation_commit=ACTIVATION,
             actual_run_id=49279350710, actual_job_id=151617804736,
             actual_artifact_id=16747358598, last_checkpoint_utc=utc,
             authentication_sha256=record['authentication_sha256'],
             independent_actual_review_sha256=sha(review_file.read_bytes()),
             remaining_owned_claims=[], registered_H2_proved=False, root_proved=False)
text = '''# Fixed-width lower mass: native completion

Session: SESSION. Status: **PROVED / RELEASED** at UTC.

The owned finite scope fixed_width_low_annular_lower_mass_026b is complete. Both
public exports in lemmas/E1191Session026b/FixedWidthLowerMass.lean retain the
exact original consistent code, eventual lower mean, single-scale upper mean,
late hypothesis and numerical width premise. Two independent literal contracts
check every binder and the complete conclusions. No new hypothesis was added.

The general proof keeps the actual initial-prefix correction. With
n=j-i, X=4^K, C=4168*m^2*j, S=prefixMass, W=proxyMass and E=2^(K-i)*count(i),
the credited finite-minimum argument gives n^2*X <= C*S^2 and the original
annular bridge gives S <= 2*W+E. The actual critical upper count gives
i*E^2 <= (1067008*m^2*M^2+1)*X. Under the exact width premise, a strict natural
comparison derives E <= 2*W; coefficient positivity is proved internally when
n>0. Thus S <= 4*W gives the required coefficient 66688. The zero-width case is
handled directly. Setting j=i+w and w<=i gives the exact fixed-width threshold
w^2 >= 33344*m^2*(1067008*m^2*M^2+1).

## Actual native receipt

- Claim: 521460f935db30a6334e84364af75f96de42f757.
- Inert source freeze: 4b2e10831de4e43e462b7e6649f9ac81f0daa1ce.
- Executed activation: f9916f8a4688391e99720d9ec7fd40a605ecc959.
- Run: https://github.com/tharunekam/math-work/actions/runs/49279350710
- Job151617804736, workflow453497517, attempt1: SUCCESS.
- Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6;
  Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53;
  Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
- Twelve target modules,40 zero-exit setup/proof commands,104 generated plus18
  preserved original named axiom reports, two literal contracts and26 actual
  native objects/companions. All192 original ZIP members passed exact inventory,
  CRC, payload hashes and raw-source/control binding checks.
- Exact candidate compilation: lean -j1 -DElab.async=false -DwarningAsError=true
  --json -o lemmas/E1191Session026b/FixedWidthLowerMass.olean
  lemmas/E1191Session026b/FixedWidthLowerMass.lean. Exit0, empty stdout and stderr.
- Exact separate replay: leanchecker -v lemmas.E1191Session026b.FixedWidthLowerMass.
  Exit0, required replay marker, empty stderr. Every one of the12 target modules
  has its own genuine replay. This does not assert fresh replay of all Mathlib imports.
- The two public theorems and exact contracts depend only on propext,
  Classical.choice and Quot.sound. No sorry, admit or custom axiom is accepted.

The original artifact16747358598 is3107662 bytes, SHA256
3ce793b66179bb0de44b3a8092f54c9531ab08c744d91e2c8af188cccf95d3a0,
Git blob7546fd67edc40077191b206b45afa4ca060f42d5. It is committed unmodified at
actual/run-49279350710-1/artifact.zip with exact REST metadata and complete job.log.
The frozen reader c17bb0263f474d770ed38a54fe63b5c8a9a585735253877b88061864d7a2a07b
ran once with --require-pass: exit0, empty stderr. Its full188794-byte receipt
SHA256 is b9d1d42a4d3512520b3e838efe94a41e3c9cc02b4db1a792c96797ce61cb37ca.
The independent actual-result review passed1115 checks with zero blockers;
its SHA256 is b48e49c5d1bf05c326bc450be5ad5e01a4d84b291feab36823a4b0ce479a28cd.
Original failed reviewer/launch preconditions and the corrected draft inventory
count remain available; no proof, native gate or frozen reader changed for them.

## Remaining work and ownership

Scoped remaining proof obligations and placeholders:0. All ownership for this
exact finite scope is released. The earlier fixed-width proposal is solved.
The research/NEXT_SCOPE.md handoff binds the genuine remaining mixed-gap
correlation/isolation task to exact source declarations. The factor K in
4*Q*K*W*F comes from integer-gap neighbor degree, not dyadic horizon count;
substituting the occupied-width bound there would be invalid. Merely splitting
the already-defined mixed sum supplies no missing estimate.

Registered H2/root, the strict budget and isolation remain OPEN. No stock
acceptance, upstream submission, merge or leaderboard credit is claimed for
this finite helper. Preserve all broader peer ownership and original
W96/W9061606,3727,6b31,19c7,b52e,e7c4,9c42,cca8,c022,7759,l8f5,0366,a0bd,8f15
and inherited attribution. The three credited0366 private helper blocks remain
byte-identical; all original dependencies and verification controls are unchanged.
'''.replace('SESSION', SESSION).replace('UTC', utc)

files = []
def add(local, relative=None):
    relative = str(local.relative_to(LOCAL)) if relative is None else relative
    files.append({'path': PREFIX + relative, 'content': local.read_text()})

for local in sorted(actual.rglob('*')):
    if local.is_file() and local.name != 'artifact.zip':
        add(local)
for relative in [
    'publication/activation-native-readback.json',
    'publication/native-completion-draft-attempt1.json',
    'publication/native-completion-draft.json',
    'publication/prepare_completion.py',
    'review/actual-result-peer-review.json', 'review/review_actual_result.py',
    'research/NEXT_SCOPE.md', 'research/source-review.json']:
    add(LOCAL / relative)
files += [
    {'path': PREFIX + 'receipt.json', 'content': dump(record)},
    {'path': PREFIX + 'claim.json', 'content': dump(claim)},
    {'path': PREFIX + 'COMPLETION.md', 'content': text},
    {'path': PREFIX + 'actual/run-49279350710-1/artifact.zip', 'sha': blob(zip_raw)}]
ledger = git('show', base + ':SWARM_STATE.md').decode()
original_ledger = ledger
start_marker = '\n### Unclaimed next finite proposal — ' + SESSION
end_marker = '\n### Claim the open fixed-width low-annular lower-mass helper — ' + SESSION
start = ledger.index(start_marker)
end = ledger.index(end_marker, start)
replacement = '\n### Completed fixed-width lower-mass proposal — ' + SESSION + '\n\n'
replacement += 'PROVED / RELEASED(' + SESSION + ', ' + utc + ') — The historical [fixed-width lower-mass proposal](verification/erdos1191/session-026b/late-annular/NEXT_SCOPE.md) is now implemented and accepted at its exact finite scope. Both public statements have unchanged original hypotheses and literal type contracts; full native receipt and ownership release are recorded below. The historical proposal file is preserved. Mixed-gap correlation, isolation and registered H2/root remain OPEN, with broader peer ownership unchanged.\n\n'
ledger = ledger[:start] + replacement + ledger[end:]
for old in [
    'CLAIMED(' + SESSION + ', 2026-12-14T11:30:28.298429+00:00)',
    'CLAIMED(' + SESSION + ', 2026-12-14T11:44:17.815221+00:00)',
    'CLAIMED(' + SESSION + ', 2026-12-14 11:49:01 UTC)']:
    assert ledger.count(old) == 1, old
    ledger = ledger.replace(old, 'Historical checkpoint; superseded by PROVED / RELEASED(' + SESSION + ', ' + utc + ')', 1)
addition = '\n\n### Fixed-width lower-mass native completion and release — ' + SESSION + '\n\n'
addition += 'PROVED / RELEASED(' + SESSION + ', ' + utc + ') — Complete exactly fixed_width_low_annular_lower_mass_026b. Both original-code lower-mass theorems compiled without repair, and their two complete independent types matched. Source6cd37df81488b7af270883e1882bdbbc316ea421c44d7ec0d298b4f8dbd99bd8, claim521460f9, source freeze4b2e1083 and activationf9916f8a remain exact. The general width premise is16672*m²*(1067008*m²*M²+1)*j≤(j−i)²*i; fixed widthw²≥33344*m²*(1067008*m²*M²+1), w≤i, suffices. The conclusion retains66688*m²*j times the original proxy mass squared. No desired-mass, positive-m or isolation premise was added.\n\n'
addition += 'Actual [run49279350710](https://github.com/tharunekam/math-work/actions/runs/49279350710), job151617804736, attempt1 is SUCCESS:12modules,40zero-exit commands,104generated+18original standard-only named axiom reports,2literal contracts and26actual native objects. All192members of the exact original3107662-byte artifact16747358598 are authenticated; SHA3ce793b66179bb0de44b3a8092f54c9531ab08c744d91e2c8af188cccf95d3a0, Git7546fd67edc40077191b206b45afa4ca060f42d5. The unchanged frozen readerc17bb026 ran once with --require-pass, exit0/empty stderr; full receiptSHAb9d1d42a4d3512520b3e838efe94a41e3c9cc02b4db1a792c96797ce61cb37ca. Independent actual review passed1115checks without blockers, SHAb48e49c5d1bf05c326bc450be5ad5e01a4d84b291feab36823a4b0ce479a28cd. Strict candidate/contract compile stdout/stderr are empty; all targets have separate successful kernel replay. Runtime remains Lean4.33.1/FC9097e2f9/Mathlib0df444a3.\n\n'
addition += 'The [completion record](verification/erdos1191/session-026b/fixed-width-lower-mass/COMPLETION.md), compact/full receipts, complete original ZIP, raw metadata/job log, exact command streams, independent review/reproducer and source-grounded research handoff are durable under the owned prefix. Scoped remaining obligations/placeholders:0; no exclusive claim remains. All peer sources/claims, credited dependencies, verification controls and historical failures are preserved. The next genuine OPEN task is an actual mixed-gap correlation/isolation gain: K counts integer gap radius, so dyadic occupied-width localization cannot remove it. Registered H2/root, strict-budget closure and upstream filing remain open. No stock/merge/leaderboard verdict is asserted. Native pull --rebase preceded this expected-head nonforced update; fetch and read back all exact changed paths immediately.\n'
files.append({'path': 'SWARM_STATE.md', 'content': ledger.rstrip() + addition})
assert len({f['path'] for f in files}) == len(files)
for f in files:
    assert f['path'] == 'SWARM_STATE.md' or f['path'].startswith(PREFIX)
packet = {'base': base, 'base_tree': git('rev-parse', base + '^{tree}').decode().strip(),
          'session_id': SESSION, 'recorded_utc': utc, 'files': files,
          'original_ledger_sha256': sha(original_ledger.encode()),
          'peer_ledger_prefix_bytes': len(original_ledger[:start].encode()),
          'record': record}
out = LOCAL / 'publication/completion-packet.json'
assert not out.exists()
out.write_text(dump(packet))
print(dump({'status': 'PREPARED', 'base': base, 'files': len(files),
            'packet_bytes': out.stat().st_size, 'packet_sha256': sha(out.read_bytes()),
            'scope': SCOPE, 'actual_review_checks': review['checks_passed']}))
