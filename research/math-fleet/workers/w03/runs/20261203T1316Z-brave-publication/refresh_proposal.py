"""Rebase the existing one-file proposal without altering shared git refs."""
import datetime
import hashlib
import io
import json
import os
import pathlib
import subprocess
import sys
import tarfile

root = pathlib.Path(__file__).resolve().parent
out = root / 'proposal-preflight'
out.mkdir(exist_ok=True)
source_git = pathlib.Path('/tmp/5e79-spiga-canonical-MpWyO1')
base = sys.argv[1] if len(sys.argv) > 1 else 'd5709df4bc50c15201ddf2692c2ad1e415608990'
original = root.parent / 'mo474969'
candidate = original / 'proposal/content/proposals/mo-474969.json'
proposal_path = 'content/proposals/mo-474969.json'
candidate_bytes = candidate.read_bytes()
assert hashlib.sha256(candidate_bytes).hexdigest() == '924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9'

def src(*args):
    return subprocess.check_output(['git', '--git-dir=' + str(source_git), *args])

repo = out / 'objects.git'
if not repo.exists():
    subprocess.run(['git', 'init', '--bare', str(repo)], check=True, capture_output=True)
(repo / 'objects/info/alternates').write_text(str(source_git / 'objects') + '\n')
index = out / 'proposal.index'
env = dict(os.environ, GIT_INDEX_FILE=str(index))

def git(*args, data=None):
    return subprocess.check_output(['git', '--git-dir=' + str(repo), *args], input=data, env=env)

absent = [proposal_path, 'statements/mo-474969.lean', 'proofs/mo-474969.lean']
for path in absent:
    assert not src('ls-tree', '--name-only', base, '--', path).strip(), path

input_paths = ['tools/proposal_check.py', 'data/catalog.json', 'data/extra.json', 'data/extra2.json', 'data/extra3.json.gz', 'content/proposals']
stage = out / 'stage'
stage.mkdir(exist_ok=True)
archive = src('archive', base, *input_paths)
with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
    tar.extractall(stage, filter='data')
dest = stage / proposal_path
dest.parent.mkdir(parents=True, exist_ok=True)
dest.write_bytes(candidate_bytes)
cmd = ['python3', '-I', 'tools/proposal_check.py', proposal_path]
check = subprocess.run(cmd, cwd=stage, text=True, capture_output=True, timeout=30)
(out / 'proposal-check.stdout').write_text(check.stdout)
(out / 'proposal-check.stderr').write_text(check.stderr)
assert check.returncode == 0, check.stdout + check.stderr
author_script = "import importlib.util,json; s=importlib.util.spec_from_file_location('proposal', 'tools/proposal_check.py'); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); p=json.load(open('content/proposals/mo-474969.json')); errors=m.check(p,'mo-474969.json','tharunekam',m.known_catalogue(skip_file='mo-474969.json')); print(json.dumps(errors)); raise SystemExit(bool(errors))"
author = subprocess.run(['python3', '-I', '-c', author_script], cwd=stage, text=True, capture_output=True, timeout=30)
assert author.returncode == 0, author.stdout + author.stderr

git('read-tree', base)
blob = git('hash-object', '-w', '--stdin', data=candidate_bytes).decode().strip()
git('update-index', '--add', '--cacheinfo', '100644,' + blob + ',' + proposal_path)
tree = git('write-tree').decode().strip()
diff = git('diff-tree', '--no-commit-id', '--name-status', '-r', base, tree).decode().splitlines()
assert diff == ['A\t' + proposal_path], diff
patch = git('diff', '--cached', '--binary', '--full-index', base, '--', proposal_path)
(out / 'proposal.patch').write_bytes(patch)
git('read-tree', base)
git('apply', '--cached', '--check', '-', data=patch)
git('apply', '--cached', '-', data=patch)
assert git('write-tree').decode().strip() == tree

receipt = {
    'checked_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'canonical_repository': 'lefttosolve2/open-math-agents',
    'canonical_base_commit': base,
    'canonical_base_tree': src('rev-parse', base + '^{tree}').decode().strip(),
    'absent_on_base': absent,
    'exact_proposal_path': proposal_path,
    'proposal_sha256': hashlib.sha256(candidate_bytes).hexdigest(),
    'proposal_git_blob': blob,
    'proposed_tree': tree,
    'full_tree_diff': diff,
    'patch_sha256': hashlib.sha256(patch).hexdigest(),
    'patch_bytes': len(patch),
    'reapplied_to_clean_index_with_identical_tree': True,
    'canonical_inputs': {p: src('rev-parse', base + ':' + p).decode().strip() for p in input_paths},
    'unchanged_checker': {'command': cmd, 'exit_code': check.returncode, 'stdout': check.stdout, 'stderr': check.stderr, 'author': 'tharunekam', 'author_check_errors': json.loads(author.stdout)},
    'proof_and_kernel_receipt': 'Unchanged exact bytes at w03 commit b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6; no repeated Lean invocation.',
    'publication_status': 'Prepared only. No GitHub branch, PR, admission or merge produced by this script.',
    'scope': 'Proposal data only. Community admission precedes statement and official proof checking.'
}
(out / 'proposal-patch-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
