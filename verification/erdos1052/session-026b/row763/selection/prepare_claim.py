#!/usr/bin/env python3
"""Bind and atomically propose one original row763 claim after a fresh pull."""
import collections, datetime, hashlib, json, re, subprocess
from pathlib import Path

ROOT = Path('/workspace/scratch/448e01ac7b0a')
REPO = ROOT / 'e1052-worktree'
OUT = ROOT / 'e1052-026b/row763/selection'
SESSION = 'sess-20261214-0607-026b'
SCOPE = 'h3_ordinary7229_row763_segmented_026b'
PREFIX = 'verification/erdos1052/session-026b/row763/'
SOURCE = '61fa3e91347285df3e135ed9ecc204f34b9a0f56'
ORIGINAL = 'lemmas/E1052H3Ced9/remaining/CellOrdinary7229.lean'
PREVIOUS = '3161d24cfa0695c5ff575aaed0df44820e826b48'

def git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=REPO)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

assert not git('status', '--porcelain').strip()
head = git('rev-parse', 'HEAD').decode().strip()
tree = git('rev-parse', 'HEAD^{tree}').decode().strip()
git('merge-base', '--is-ancestor', PREVIOUS, head)
ledger_raw = git('show', 'HEAD:SWARM_STATE.md')
ledger = ledger_raw.decode()
specific = re.compile(r'(?i)(?:\b(?:row|packet)[ _-]?763(?![0-9])|ordinary[_ .-]?7229(?![0-9])|ordinary-152-7229\b)')
assert not specific.search(ledger), 'A peer already identifies this exact target; yield'
bare_pattern = re.compile(r'(?<![a-zA-Z0-9])(?:763|7229)(?![a-zA-Z0-9])')
bare = [(i + 1, line) for i, line in enumerate(ledger.splitlines()) if bare_pattern.search(line)]
# This single immutable historical line was manually inspected:763 is a PR
# number in an unrelated prime-index proof, not a finite-row identifier.
old_lines = git('show', PREVIOUS + ':SWARM_STATE.md').decode().splitlines()
old_pr_line = next(line for line in old_lines if '[#763](https://github.com/tharunekam/math-work/pull/763)' in line)
assert old_pr_line.startswith('PROVED(sess-20261208-2247-d20f94,') and 'Prime-index scope released' in old_pr_line
without_link = old_pr_line.replace('[#763](https://github.com/tharunekam/math-work/pull/763)', '')
assert not bare_pattern.search(without_link)
assert len(bare) == 1 and bare[0][1] == old_pr_line, 'A new bare identity mention needs manual review'
ranges = []
for i, line in enumerate(ledger.splitlines()):
    for match in re.finditer(r'(?i)(?:rows?|packets?)\s*:?\s*(\d{3})(?![0-9])\s*[-–]\s*(\d{3})(?![0-9])', line):
        if int(match[1]) <= 763 <= int(match[2]):
            ranges.append([i + 1, line])
assert not ranges, 'A covering row-range claim needs review'
paths = git('ls-tree', '-r', '--name-only', 'HEAD').decode().splitlines()
target_paths = [path for path in paths if re.search(r'(?i)(?:row|packet)[_-]?763\b|ordinary7229(?![0-9])|rows761-763|rows763-765', path)]
assert target_paths == [ORIGINAL], target_paths
original = git('show', SOURCE + ':' + ORIGINAL)
assert len(original) == 1365 and sha(original) == '5803f7526d4f6308572f556e18870e963e0d4aa3ea556318d196d2d8fc159a6d'
blob = git('rev-parse', SOURCE + ':' + ORIGINAL).decode().strip()
assert blob == 'aba1cd920469f20e4c69d5fef792f868c2bf4234'
assert git('show', 'HEAD:' + ORIGINAL) == original, 'Original target was already changed'
manifest_bytes = (ROOT / 'e1052-026b/selection-next/original-manifest.json').read_bytes()
failure_bytes = (ROOT / 'e1052-026b/selection-next/failures175.json').read_bytes()
assert sha(manifest_bytes) == 'bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04'
assert sha(failure_bytes) == '90c6029b3269e9909afb7c4b11397dc7362a2808cada6737a4dc45af3572a1eb'
row = json.loads(manifest_bytes)['rows'][763]
failure = next(item for item in json.loads(failure_bytes) if item['index'] == 763)
assert failure['original_record']['row'] == row
assert row['base'] == 7229 and row['original_index'] == 152 and row['mode'] == 'ordinary'
assert original.decode().count(row['certificate']) == 2
assert 'excessive memory consumption' in failure['compile_stdout']
word = int(row['certificate'], 16) >> 7
counts = collections.Counter()
while word:
    if word & 1:
        counts[8] += 1
        word >>= 1
    else:
        counts[1 if word & 2 else 0] += 1
        word >>= 2
assert counts == {0: 78, 1: 342, 8: 711} and sum(counts.values()) == 1131
assert int(row['certificate'], 16) % 128 == 49
utc = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')
source = {'commit': SOURCE, 'path': ORIGINAL, 'git_blob': blob, 'bytes': len(original), 'sha256': sha(original)}
selection = {'schema': 'e1052-next-original-leaf-selection-v1', 'session_id': SESSION, 'utc': utc, 'fresh_head': head,
    'complete_ledger': {'bytes': len(ledger_raw), 'sha256': sha(ledger_raw), 'git_blob': git('rev-parse', 'HEAD:SWARM_STATE.md').decode().strip()},
    'specific_target_mentions': [], 'bare_identity_mentions': bare, 'covering_range_mentions': ranges, 'target_tree_paths': target_paths,
    'bare_mention_manual_review': {'reason': '763 is the unrelated historical PR number; no row/base identity remains after removing its exact Markdown link.',
                                 'immutable_review_base': PREVIOUS, 'exact_line_sha256': sha(old_pr_line.encode())},
    'recent_native_history': git('log', '-25', '--format=%H %cI %s').decode().splitlines(),
    'selection': 'Smallest encoded-action ordinary row in the original175-failure set with no target claim/completion; no stale takeover.',
    'previous_completed_scope': {'row': 765, 'completion_commit': PREVIOUS, 'status': 'PROVED_RELEASED', 'exact_readback_passed': True},
    'source': source, 'manifest_row': row, 'encoded_actions': 1131, 'action_counts': dict(sorted(counts.items())),
    'cutoff_exponent': 49, 'search_exponent': 53, 'nominal_fuel32_chunks': 36, 'actual_segments': None,
    'full_cursor_terminal_required': [[], 0], 'historical_failure_record': failure, 'takeover': False}
claim = {'schema': 'e1052-single-original-leaf-claim-v1', 'session_id': SESSION, 'utc': utc, 'scope': SCOPE,
    'status': 'CLAIMED', 'base_commit': head,
    'original': {'row': 763, 'base': 7229, 'index': 152, 'mode': 'ordinary', 'exponent': 53, 'cutoff_exp': 49,
                 'certificate': row['certificate'], 'actions': 1131, 'action_counts': dict(sorted(counts.items())),
                 'source_commit': SOURCE, 'path': ORIGINAL, 'git_blob': blob, 'bytes': len(original), 'sha256': sha(original),
                 'original_failure_record': failure},
    'source_sorry_count': 0, 'original_contracts_unproved': 3,
    'owned_paths': ['lemmas/E1052Session026b/Row763/', PREFIX, '.github/workflows/e1052-row763-026b.yml'],
    'historical_failure_authority': {'commit': 'f374f461ee443b6ee677d267a999f79b74fd1ce1',
        'path': 'verification/erdos1052/session-9464/h3-grid-reconciliation/results/failure-records.json',
        'git_blob': '0e9d51ed991bc2bfff772d770945fe692dbab18f', 'sha256': sha(failure_bytes), 'records': 175},
    'new_lean_execution': False, 'proof_accepted': False, 'takeover': False, 'other_own_e1052_unfinished_scopes': []}
note = f'''\n\n### Original row763 atomically claimed — {SESSION}\n\nCLAIMED({SESSION}, {utc}) — {SCOPE}. Own exactly original packet763, ordinary base7229, table index152, search exponent53, cutoff2^49, and its unchanged original position/accepted/closed triple.\n\nThe complete fresh ledger at{head}, target tree and recent native history contain no exact target or covering-range claim/completion. The only bare763 mention is the immutable historical PR#763 link in the unrelated prime-index section; its exact line and manual distinction are bound in selection.json. The current original source is byte-identical to the immutable original. No stale-claim takeover is used.\n\nOur previous row765 is fully PROVED_RELEASED at{PREVIOUS}, with45 exact receipt readbacks,18 unchanged core files,38 proved source modules and528 independent actual-review checks. No own E1052 scope remains unfinished before this claim.\n\nOriginal{SOURCE}:{ORIGINAL},1365bytes, blob{blob}, SHA256{sha(original)}. Preserve the genuine monolithic kernel-memory failure after87.93763seconds under-M5000 and its original classification/raw diagnostics. Do not repeat that monolithic dead end.\n\nOwn only lemmas/E1052Session026b/Row763/, {PREFIX} and .github/workflows/e1052-row763-026b.yml. Use accepted row765 full-cursor fuel32 composition with byte-identical verifier, runtime and original helpers.1131 encoded instructions imply36 minimum chunks; actualN is unknown, and all code-zero pending work must continue to exactly([],0). Preserve the full original certificate, every state/guard, search53 versus cutoff49, independent literal types, strict single-thread3500MiB/300second compiler and separate kernel replay, standard-only named axioms and complete original evidence. Preserve original authorship, all peers and b3e8 H3 assembly/publication. One finite row remains unproved; source placeholders0. Native pull--rebase precedes the expected-head nonforced claim update; immediate fetch/readback precedes proof work.\n'''
files = {PREFIX + 'claim.json': json.dumps(claim, indent=2) + '\n',
         PREFIX + 'selection/selection.json': json.dumps(selection, indent=2) + '\n',
         PREFIX + 'selection/CellOrdinary7229.lean': original.decode(),
         PREFIX + 'selection/previous-row765-readback.json': (ROOT / 'e1052-026b/row765/publication/completion-readback.json').read_text(),
         'SWARM_STATE.md': ledger + note}
plan = {'base_head': head, 'base_tree': tree, 'files': files,
        'identities': [{'path': path, 'bytes': len(text.encode()), 'sha256': sha(text.encode()),
                        'git_blob': hashlib.sha1(b'blob ' + str(len(text.encode())).encode() + b'\0' + text.encode()).hexdigest()}
                       for path, text in files.items()]}
OUT.mkdir(parents=True, exist_ok=True)
(OUT / 'CellOrdinary7229.lean').write_bytes(original)
(OUT / 'claim-upload.json').write_text(json.dumps(plan))
(OUT / 'selection.json').write_text(json.dumps(selection, indent=2) + '\n')
(OUT / 'claim.json').write_text(json.dumps(claim, indent=2) + '\n')
print(json.dumps({'head': head, 'tree': tree, 'row': 763, 'actions': 1131, 'counts': dict(counts),
                  'cutoff': 49, 'files': len(files), 'upload_bytes': (OUT / 'claim-upload.json').stat().st_size}))
