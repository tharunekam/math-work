"""Compute a hypothetical one-file public-fork tree, without updating any remote reference."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('repo',type=Path,help='Local bare Git reference with the immutable upstream commit and trees')
parser.add_argument('base')
parser.add_argument('source',type=Path)
parser.add_argument('expected_sha256')
args=parser.parse_args()
target='proofs/opg-exact-colorings-of-graphs.R2.H1.R1.H1.lean'
upstream=['git','--git-dir='+str(args.repo)]
def git(*command, data=None):
    return subprocess.check_output(upstream+list(command),input=data)
def tree_rows(spec):
    rows=git('ls-tree','-z',spec).split(b'\x00')
    assert rows.pop()==b''
    parsed={}
    for row in rows:
        header,name=row.split(b'\t',1)
        assert name not in parsed
        parsed[name]=header
    return parsed
def write_tree(rows):
    raw=b''.join(header+b'\t'+name+b'\x00' for name,header in rows.items())
    return git('mktree','-z','--missing',data=raw).strip()
assert git('rev-parse',args.base+'^{commit}').strip().decode()==args.base
data=args.source.read_bytes()
digest=sha256(data).hexdigest()
assert digest==args.expected_sha256
blob=git('hash-object','-w','--stdin',data=data).strip()
old_root=git('rev-parse',args.base+'^{tree}').strip()
old_proofs=git('rev-parse',args.base+':proofs').strip()
proofs=tree_rows(old_proofs)
assert write_tree(proofs)==old_proofs
leaf=target.split('/')[1].encode()
assert leaf not in proofs
proofs[leaf]=b'100644 blob '+blob
new_proofs=write_tree(proofs)
root=tree_rows(old_root)
assert write_tree(root)==old_root and root[b'proofs']==b'040000 tree '+old_proofs
root[b'proofs']=b'040000 tree '+new_proofs
new_root=write_tree(root)
changed=git('diff-tree','--no-commit-id','--no-renames','--name-status','-r',old_root,new_root).decode().strip()
assert changed=='A\t'+target
assert git('rev-parse',new_root.decode()+':'+target).strip()==blob
print(json.dumps({'base_commit':args.base,'old_root':old_root.decode(),'old_proofs_tree':old_proofs.decode(),
    'new_proofs_tree':new_proofs.decode(),'new_root':new_root.decode(),'proof_blob':blob.decode(),
    'sha256':digest,'bytes':len(data),'change':changed,'new_proofs_entry_count':len(proofs)},indent=1))
