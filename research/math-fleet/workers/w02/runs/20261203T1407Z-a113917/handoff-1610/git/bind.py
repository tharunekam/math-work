"""Bind the exact accepted proof to a verified upstream base without using the checkout index."""
from pathlib import Path
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
import subprocess

out = Path(__file__).resolve().parent
workspace = out.parents[2]
repo = workspace / 'upstream-checker'
base = 'ac076b127c02829afe6a2a68c83e51a0d71b34bf'
target = 'oeis-a113917.R1.H2.R1.H1'
path = f'proofs/{target}.lean'
source = workspace / 'a113917' / 'implementation' / 'grouped' / f'{target}.lean'
local_ref = f'refs/handoff/{target}/{base}'
branch = 'math-fleet/proof/' + sha256(target.encode()).hexdigest()
inputs_file = out.parent / 'inputs-ac076.json'
accepted = source.parent / 'official'
inputs = json.loads(inputs_file.read_text())
official = json.loads((accepted / 'command-receipt.json').read_text())
assert inputs['base'] == base and len(inputs['inputs']) == 14
assert all(x['match'] and x['new_base_blob'] == official['inputs'][x['path']]['git_blob'] for x in inputs['inputs'])
assert len(source.read_bytes()) == official['bytes'] == 395105
assert sha256(source.read_bytes()).hexdigest() == official['candidate_sha256'] == '44759b08468ac94ac87dba2484e7fd0ddbff66b2cb50ec10e39909def28e0734'
assert official['verdict']['verdict'] == 'accepted'
env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0', GIT_INDEX_FILE=str(out/'alternate.index'))
def git(*args):
    return subprocess.check_output(['git','-C',str(repo), *args], env=env)
def git_line(*args):
    return git(*args).decode().strip()
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
active_index = repo / '.git' / 'index'
active_before = (git_line('rev-parse','HEAD'), digest(active_index))
assert not git('ls-tree', base, '--', path)
blob = git_line('hash-object','-w',str(source))
assert blob == official['candidate_git_blob'] == '0116c550c4068d62836204f98bd5730a64151ea8'
git('read-tree', base)
git('update-index','--add','--cacheinfo',f'100644,{blob},{path}')
tree = git_line('write-tree','--missing-ok')
ref_result = subprocess.run(['git','-C',str(repo),'show-ref','--verify','--hash',local_ref],env=env,capture_output=True)
if ref_result.returncode == 0:
    head = ref_result.stdout.decode().strip()
else:
    head = git_line('-c','user.name=Tharun','-c','user.email=87104995+tharunekam@users.noreply.github.com','commit-tree',tree,'-p',base,'-m','Prove boundedness of the base-six zero-split orbit')
    git('update-ref',local_ref,head,'0'*40)
assert git_line('show','-s','--format=%P',head) == base
assert git_line('rev-parse',head+'^{tree}') == tree
assert git_line('diff-tree','--no-commit-id','--no-renames','-r','--name-status',base,head) == 'A\t'+path
assert git_line('ls-tree',head,'--',path) == '100644 blob '+blob+'\t'+path
assert git('cat-file','blob',head+':'+path) == source.read_bytes()
print(f'head={head} tree={tree} local_ref={local_ref}',flush=True)
bundle=out / f'{target}-ac076.bundle'
git('bundle','create',str(bundle),local_ref,'^'+base)
check=subprocess.run(['git','-C',str(repo),'bundle','verify',str(bundle)],env=env,capture_output=True,check=True)
(out/'bundle-verify.txt').write_bytes(check.stdout+check.stderr)
assert git_line('bundle','list-heads',str(bundle)) == head+' '+local_ref
headers = bundle.read_bytes().split(b'\n\n',1)[0].decode().splitlines()
assert [x.split()[0][1:] for x in headers if x.startswith('-')] == [base]
assert active_before == (git_line('rev-parse','HEAD'),digest(active_index))
receipt = {
    'created_at':datetime.now(timezone.utc).isoformat(), 'target':target, 'path':path,'base':base,
    'base_tree':git_line('rev-parse',base+'^{tree}'),'tree':tree,'head':head,'sole_change':'A '+path,
    'mode':'100644','file_bytes':395105,'file_sha256':official['candidate_sha256'],'file_blob':blob,
    'local_ref':local_ref,'canonical_remote_ref':'refs/heads/'+branch,
    'fork_ref_verified':False,'upstream_pr':None,'merge_observed':False,
    'official_verdict':'accepted','official_verdict_sha256':digest(accepted/'verdict.json'),
    'official_receipt_sha256':digest(accepted/'command-receipt.json'),'official_receipt_url':json.loads((out.parent/'metadata.json').read_text())['official_command_receipt'],
    'base_inputs_receipt':'../inputs-ac076.json','base_inputs_receipt_sha256':digest(inputs_file),'all_14_inputs_equal':True,
    'active_checkout_head_and_index_unchanged':True,'source_side_runtime_rerun':False,
    'bundle':bundle.name,'bundle_bytes':bundle.stat().st_size,'bundle_sha256':digest(bundle),'bundle_base_prerequisite':base,
    'head_author':git_line('show','-s','--format=%an <%ae>',head),
    'head_committer':git_line('show','-s','--format=%cn <%ce>',head),
}
(out/'candidate-head-binding.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
