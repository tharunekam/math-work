"""Prepare the exact one-file public-fork update without rewriting published history."""
from pathlib import Path
import hashlib,json,subprocess
root=Path(__file__).resolve().parent
ori='f23406421331edab8d05630a459c149eb145769e'
old='94e053771925b0e0a451c297a9dfc8d58640070f'
new='52a995c12676b8720962df01a3b0f78fb148f41e'
record=json.loads((root/'clean-fork-H2-git-comparison.json').read_text())
assert record['snapshot']==ori and record['immutable_blob']==old
path=record['target']; name=path.removeprefix('proofs/')
remote='batch/w844-a247824-verified-endpoints-58f2b5d0'
assert [ori,'refs/heads/'+remote] in record['owned_refs']
p=root.parent/'clean-fork-H2-stage.git'
if not p.exists():
    subprocess.run(['git','init','-q','--bare',p],check=True)
    (p/'objects/info/alternates').write_text(str(root.parents[1]/'w406-native/intake-r3/priority.git/objects')+'\n')
def git(args,raw=None):
    return subprocess.check_output(['git','--git-dir='+str(p),*args],input=raw)
def ref(s):return git(['rev-parse',s]).decode().strip()
source=(root/'accepted-H2-6G-source.lean').read_bytes()
assert git(['hash-object','-w','--stdin'],source).decode().strip()==new
def replace(tree,key,before,after):
    rows=git(['ls-tree','-z',tree]).split(b'\0')[:-1];newrows=[];n=0
    for row in rows:
        left,sep,right=row.partition(b'\t')
        if right.decode()==key:
            mode,kind,blob=left.split();assert blob.decode()==before
            left=b' '.join((mode,kind,after.encode()));n+=1
        newrows.append(left+sep+right)
    assert n==1
    return git(['mktree','-z','--missing'],b'\0'.join(newrows)+b'\0').decode().strip()
before_root=ref(ori+'^{tree}');before_proofs=ref(ori+':proofs')
after_proofs=replace(before_proofs,name,old,new)
after_root=replace(before_root,'proofs',before_proofs,after_proofs)
changes=git(['diff-tree','--no-renames','-r','--raw',before_root,after_root]).decode().splitlines()
assert len(changes)==1 and old in changes[0] and new in changes[0] and changes[0].endswith('\t'+path)
r={'public_repository':'tharunekam/open-math-agents','branch':remote,'prior_head':ori,'old_tree':before_root,'new_tree':after_root,'old_proofs_tree':before_proofs,'new_proofs_tree':after_proofs,'sole_diff':changes[0],'path':path,'source_sha256':hashlib.sha256(source).hexdigest(),'source_bytes':len(source),'check_commit':'d65fc84ac6e34bdca93be6bcb57bd8042349d65e','archive_intake':'https://github.com/tharunekam/math-work/pull/385','state':'LOCAL_REVIEWED_TREE'}
(root/'clean-fork-H2-tree.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
