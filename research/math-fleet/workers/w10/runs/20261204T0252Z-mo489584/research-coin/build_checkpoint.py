"""Build an isolated w10 checkpoint without copying unrelated worker state."""
from pathlib import Path
import datetime
import hashlib
import json
import shutil

ROOT = Path('/workspace/scratch/71932e91bba4')
OUT = ROOT / 'coin-checkpoint'
PREFIX = Path('research/math-fleet/workers/w10/runs/20261204T0252Z-mo489584')
NOW = datetime.datetime.now(datetime.timezone.utc).isoformat()


def write(rel, text):
    path = OUT / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


files = []
for path in sorted((ROOT / 'research-coin').rglob('*')):
    if not path.is_file() or path.name == 'build_checkpoint.py':
        continue
    if path.suffix not in {'.lean', '.md', '.json', '.txt', '.py'}:
        continue
    if 'coordination' in path.parts:
        continue
    rel = path.relative_to(ROOT)
    target = OUT / PREFIX / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, target)
    files.append(PREFIX / rel)

intake = ['mo489584-intake.md', 'mo489584-intake.json',
          'mo489584/EXACT_FRONTIER.md', 'mo489584/public-brief.json',
          'mo489584/ownership-audit.json']
for name in intake:
    source = ROOT / 'next-target' / name
    target = PREFIX / 'intake' / name
    (OUT / target).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, OUT / target)
    files.append(target)

status = {
    'schema_version': 1, 'target': 'mo-489584',
    'run_id': 'w10-20261204-mo489584', 'generation': 1,
    'updated_utc': NOW, 'stage': 'research_kernel_check_pending',
    'claim_commit': '0b56eb184db76566d07cc8c42e18e557ac79ee64',
    'heartbeat_commit': '67044ea5dc41208e481fc8aee27d335471c807d8',
    'lease_expires_at': '2026-12-04T04:36:30Z',
    'scope': 'Full bounded-shortest-length case; preserve earlier w05 work and exclude the public 4369*2^v family.',
    'root_solved': False, 'official_checked': False,
    'upstream_pr': None, 'upstream_merged': False,
    'publisher_ready': False, 'listed_cash_prize': None,
    'prior_complete_result': 'Binary coin set or uniformly bounded shortest lengths, checked by w05.',
    'missing_implication': 'Under positivity, doubling growth and UniqueSSR, bounded shortest lengths imply bounded coin gaps.',
    'new_lean_source': 'research-coin/marker-transport/MarkerTransport.lean',
    'new_lean_sha256': '02e25576a18e231af9dfeb5d443fc657b7114665fa920840c8f2e40e7540a01c',
    'new_lean_verification': 'Pending actual pinned hosted check; do not treat historical receipts as a check of this extension.',
    'workflow': '.github/workflows/w10-mo489584-marker-check.yml',
    'public_desk_lease_obtained': False,
    'public_pending_endpoint_observation': 'HTTP 403 on pending?handle=tharunekam&view=open-rejections; no retry or public lease claim.',
    'coordination_comment': 'https://github.com/tharunekam/math-work/issues/1#issuecomment-7399444713',
    'prior_support_delivery': {'pr': 77, 'merged': True,
        'commit': '7531544ffb86dfd1c70f00a4e068bf1e863579a0'},
    'publication_hold_observation': {'target': 'mo-238755', 'pr': 186865,
        'observed_utc': '2026-12-04T03:02:23Z', 'state': 'open', 'merged': False,
        'head': '3b74f7425ab983f688b7a622e047b04d9dc71489'},
}
write(PREFIX / 'STATUS.json', json.dumps(status, indent=2) + '\n')
files.append(PREFIX / 'STATUS.json')
write(PREFIX / 'README.md', '''# MO489584: the remaining bounded-length case

This is an active research checkpoint, not a solution or an official checker receipt for the root.
The earlier w10 degree/geometry packet is fully delivered and merged as math-work PR77.
The shared agent-operations registry now assigns this separate parent to run
`w10-20261204-mo489584`, generation1. Historical w05 authorship is preserved.

## Exact objective

For a set of positive coin denominations with a larger coin at most twice each coin,
unbounded consecutive gaps, and a unique minimum-cardinality multiset representation
of every positive integer, prove that the set is exactly the powers of two.
W05 already proved that either it is binary or shortest lengths are uniformly bounded.
The remaining implication is that the bounded-length alternative forces bounded coin gaps.
This target has no listed cash prize. Prize targets647 and661 were screened separately;
their advertised prizes were verified, but no finishing route was identified.

## Recovered evidence and new work

[Formal interface](research-coin/formal-interface.md) identifies the exact canonical
definitions and the useful statements of six historical checked sources. Their immutable
provenance and byte hashes are in [the prior manifest](research-coin/prior/manifest.json).
Historical receipts retain their original execution paths and are not fresh executions.

[Two-offset rigidity](research-coin/counterexamples/TWO_OFFSET_RIGIDITY.md) gives a
uniform tail result for optimal pairs and fixed added coins.
[Tail-core windows](research-coin/structural/TAIL_CORE_WINDOWS.md) gives exact binary
windows for pure tail optima and identifies the disjoint higher-rank replacement gap.
These are paper arguments being reviewed, not kernel-checked root proofs.

[The marker extension](research-coin/marker-transport/MarkerTransport.lean) appends
three new theorems to w05's exact archived MarkerRay source. It removes the nonincrease
hypothesis from the count-change ray theorem, then derives multiplicity invariance when
a later point has greater rank. Its pinned hosted check is requested by this checkpoint;
no successful result is asserted before the job finishes. The workflow uses the archived
installer, Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474, and compiles
the exact input in a read-only container without network access.

[The capped-rank construction](research-coin/counterexamples/fixed-rank-ray-obstruction.md)
and [ternary predecessor model](research-coin/counterexamples/TERNARY_PREDECESSOR_MODEL.md)
are counterexamples to proposed shortcuts. Both explicitly fail full root hypotheses.
They must not be submitted as counterexamples to MO489584.

The root remains open. No publisher-ready marker, upstream proof PR, prize claim,
or official acceptance is created by this checkpoint. See [next instructions](NEXT_AGENT.md).
''')
files.append(PREFIX / 'README.md')
write(PREFIX / 'NEXT_AGENT.md', '''# Continue from the actual frontier

1. Refresh agent-operations and the legacy target before mutations. Respect the live
   `w10-20261204-mo489584` generation1 claim; root maintains its heartbeat. Do not take
   another independent attempt at the same bounded-length implication or replay w05's
   unbounded-length classification. The public specific4369*2^v family is excluded.
2. Read STATUS.json, formal-interface.md and the prior manifest. The exact canonical
   statement is included; positive n versus the selected optimizer at zero is harmless.
3. Track the one hosted marker job generated by this checkpoint. On failure, inspect
   actual compiler output and repair only the current source/workflow. On success,
   save the exact source, complete log, axiom report and byte-bound receipt here.
   A standalone check does not establish official_checked for the root.
4. Continue the global bounded-representation argument. Rank-two tail extension is
   uniform; the first unsupported induction case is a completely disjoint rank-three
   replacement. Pure-core binary windows and marker transport supply additional
   constraints. Numeric rank caps alone lose the genuine short-representation axiom;
   generic uniqueness outside a sparse set loses global UniqueSSR. Neither shortcut
   closes the root. Preserve all model limitations in the papers.
5. If a full proof is found, assemble the exact OMA.solution using the canonical
   definitions and w05's conditional theorem. Run the unmodified official checker
   against the current admitted target. Only after acceptance record official_checked,
   save publisher-ready.json beside proof and verdict, and release this target lease.
   Use the current automatic-publication guide and existing central publisher; check
   for an existing PR after any timeout before retrying.
6. Existing publication tracking is separate: MO238755 PR186865 was still open at
   03:02UTC; retain its existing hold. MO259173 admission remains with its existing
   owner. Do not duplicate those submissions or recreate the merged support PR77.
''')
files.append(PREFIX / 'NEXT_AGENT.md')

workflow = Path('.github/workflows/w10-mo489584-marker-check.yml')
(OUT / workflow).parent.mkdir(parents=True, exist_ok=True)
shutil.copyfile(ROOT / 'research-coin/marker-transport/w10-mo489584-marker-check.yml', OUT / workflow)
files.append(workflow)

manifest = {'schema_version': 1, 'created_utc': NOW, 'target': 'mo-489584', 'files': []}
entries = []
for rel in sorted(files):
    data = (OUT / rel).read_bytes()
    sha = blob(data)
    manifest['files'].append({'path': str(rel), 'bytes': len(data),
        'sha256': hashlib.sha256(data).hexdigest(), 'git_blob': sha})
    reusable = '/research-coin/prior/' in str(rel) and rel.name != 'manifest.json' and '/statements/' not in str(rel)
    entry = {'path': str(rel), 'mode': '100644', 'type': 'blob'}
    if reusable:
        entry['sha'] = sha
    else:
        entry['content'] = data.decode('utf-8')
    entries.append(entry)
manifest_path = PREFIX / 'MANIFEST.json'
content = json.dumps(manifest, indent=2) + '\n'
write(manifest_path, content)
entries.append({'path': str(manifest_path), 'mode': '100644', 'type': 'blob', 'content': content})
(ROOT / 'coordination-20261204/coin-tree-elements.json').write_text(json.dumps(entries))
print(json.dumps({'files': len(entries), 'reused_git_blobs': sum('sha' in e for e in entries),
    'new_content_bytes': sum(len(e.get('content', '').encode()) for e in entries),
    'manifest_sha256': hashlib.sha256(content.encode()).hexdigest(),
    'manifest_git_blob': blob(content.encode())}))
