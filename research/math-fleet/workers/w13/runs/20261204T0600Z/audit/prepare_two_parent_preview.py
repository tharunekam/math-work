#!/usr/bin/env python3
"""Create local, unreferenced integration preview objects; never write a ref."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess

BASE = Path('/workspace/scratch/98d29b06f1da')
WORK = BASE / 'math-work'
SOURCE = BASE / 'open-math-agents'
PREVIEW = BASE / 'ci-reconciliation-preview.git'
AUDIT = WORK / 'research/math-fleet/workers/w13/runs/20261204T0600Z/audit'
PACKETS = WORK / 'cleanup/failed143-checker-refresh-20261204'
MAIN = '1628738516e1604b29f22905af0a2a9a092fb75c'
ENV = {**os.environ, 'GIT_NO_LAZY_FETCH':'1',
       'GIT_AUTHOR_NAME':'Math fleet integration preview',
       'GIT_AUTHOR_EMAIL':'preview@example.invalid',
       'GIT_COMMITTER_NAME':'Math fleet integration preview',
       'GIT_COMMITTER_EMAIL':'preview@example.invalid',
       'GIT_AUTHOR_DATE':'2026-12-04T07:30:00Z',
       'GIT_COMMITTER_DATE':'2026-12-04T07:30:00Z'}

def git(repo, *args, data=None, check=True):
    return subprocess.run(['git','-C',str(repo),*args], input=data, env=ENV,
                          capture_output=True, check=check)

if not PREVIEW.exists():
    subprocess.run(['git','init','--bare','--quiet',str(PREVIEW)],env=ENV,check=True)
source_common = Path(git(SOURCE,'rev-parse','--git-common-dir').stdout.decode().strip())
if not source_common.is_absolute():
    source_common = (SOURCE/source_common).resolve()
(PREVIEW/'objects/info').mkdir(parents=True,exist_ok=True)
(PREVIEW/'objects/info/alternates').write_text(str(source_common/'objects')+'\n')
if (source_common/'shallow').exists():
    (PREVIEW/'shallow').write_bytes((source_common/'shallow').read_bytes())
assert not git(PREVIEW,'for-each-ref').stdout.strip()

def entries(treeish):
    result={}
    for row in git(PREVIEW,'ls-tree','-z',treeish).stdout.split(b'\0'):
        if row:
            metadata,name=row.split(b'\t',1)
            mode,kind,sha=metadata.split()
            result[name]=(mode,kind,sha)
    return result

def tree(records):
    data=b''.join(b' '.join(records[name])+b'\t'+name+b'\0' for name in sorted(records))
    # Unchanged main entries are immutable IDs from the pinned tree; their
    # unrelated source blobs need not be downloaded from the partial clone.
    # The one inserted proof blob was materialized and verified above.
    return git(PREVIEW,'mktree','--missing','-z',data=data).stdout.decode().strip()

original_root=entries(MAIN)
original_proofs=entries(MAIN+':proofs')
rows=[]
for item in json.loads((PACKETS/'PACKET_INDEX.json').read_text())['packets']:
    path=item['proof_path']
    original=item['source_head']
    content=(WORK/item['packet_path']/'inputs'/path).read_bytes()
    assert hashlib.sha256(content).hexdigest()==item['proof_sha256']
    blob=git(PREVIEW,'hash-object','-w','--stdin',data=content).stdout.decode().strip()
    assert blob==item['proof_git_blob']
    name=path.removeprefix('proofs/').encode()
    assert name not in original_proofs
    proofs=dict(original_proofs)
    proofs[name]=(b'100644',b'blob',blob.encode())
    proof_tree=tree(proofs)
    root=dict(original_root)
    old_root_mode,old_root_kind,_=root[b'proofs']
    assert old_root_kind==b'tree'
    root[b'proofs']=(old_root_mode,old_root_kind,proof_tree.encode())
    new_tree=tree(root)
    message=('LOCAL PREVIEW ONLY: integrate existing PR '+str(item['pr'])+'\n\n'
             'Original-Proof-Commit: '+original+'\n'
             'Proof-SHA256: '+item['proof_sha256']+'\n').encode()
    preview=git(PREVIEW,'commit-tree',new_tree,'-p',original,'-p',MAIN,data=message).stdout.decode().strip()
    preview_headers=git(PREVIEW,'cat-file','commit',preview).stdout.split(b'\n\n',1)[0]
    parents=[line.removeprefix(b'parent ').decode() for line in preview_headers.split(b'\n')
             if line.startswith(b'parent ')]
    assert parents==[original,MAIN]
    merge_base=git(PREVIEW,'merge-base',MAIN,preview).stdout.decode().strip()
    assert merge_base==MAIN
    assert git(PREVIEW,'merge-base','--is-ancestor',original,preview,check=False).returncode==0
    diff=git(PREVIEW,'diff','--no-renames','--name-status',MAIN+'...'+preview).stdout.decode().strip()
    assert diff=='A\t'+path
    current_blob=git(PREVIEW,'rev-parse',preview+':'+path).stdout.decode().strip()
    assert current_blob==blob
    original_bytes=git(SOURCE,'cat-file','commit',original).stdout
    assert git(PREVIEW,'cat-file','commit',original).stdout==original_bytes
    author=next(x.decode().removeprefix('author ') for x in original_bytes.split(b'\n') if x.startswith(b'author '))
    rows.append({'pr':item['pr'],'original_head':original,'original_author_header':author,
        'original_commit_bytes_sha256':hashlib.sha256(original_bytes).hexdigest(),
        'main':MAIN,'preview_tree':new_tree,'preview_proofs_tree':proof_tree,
        'preview_commit':preview,'preview_commit_is_not_for_publication':True,
        'parents':parents,'merge_base':merge_base,'original_head_is_ancestor':True,
        'diff_against_main':diff,'proof_blob':blob,'proof_sha256':item['proof_sha256'],
        'original_commit_bytes_unchanged':True,
        'parent_remote_update_shape':{'expected_sha':original,'force':False}})
assert not git(PREVIEW,'for-each-ref').stdout.strip()
out={'checked_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'preview_repository':str(PREVIEW),'method':'Isolated local bare object store with read-only alternates into the source clone. No Git refs were created or moved.',
    'main':MAIN,'checks':'Each preview retains both original head and current main as parents, preserves original commit bytes, has main as merge-base, and adds exactly the immutable proof blob.',
    'preview_identity':'Synthetic preview identity is deliberately not a proof author. Preview commit hashes are not proposed for publication; root should create an authenticated maintenance commit with the same verified tree and parents after final gates.',
    'remote_mutations_performed':[],'previews':rows}
(AUDIT/'CI_TWO_PARENT_PREVIEW.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps(out,indent=2))
