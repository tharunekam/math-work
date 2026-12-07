"""Replay the small prerequisite Git pack in a new object store containing only its canonical base objects."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from datetime import datetime,timezone
import subprocess,json,sys
here=Path(__file__).resolve().parent;repo=Path(sys.argv[1]).resolve()
meta=json.loads((here/'release.json').read_bytes());pack=(here/'clean-parent.pack').read_bytes()
assert len(pack)==meta['git_pack_bytes'] and sha256(pack).hexdigest()==meta['git_pack_sha256']
def git(directory,*args,data=None,check=True):
 return subprocess.run(['git','-C',directory,*args],input=data,capture_output=True,check=check)
def read(directory,*args):return git(directory,*args).stdout.decode().strip()
base=meta['parent_commit'];head=meta['clean_commit'];root=read(repo,'rev-parse',base+'^{tree}');reduction=read(repo,'rev-parse',base+':reductions')
with TemporaryDirectory(dir=here) as temp:
 git(temp,'init','--quiet','--bare')
 objects={}
 for kind,oid in [('commit',base),('tree',root),('tree',reduction)]:
  raw=git(repo,'cat-file',kind,oid).stdout
  assert git(temp,'hash-object','-w','-t',kind,'--stdin',data=raw).stdout.decode().strip()==oid
  objects[oid]={'type':kind,'bytes':len(raw)}
 assert git(temp,'cat-file','-e',head,check=False).returncode !=0
 installed=git(temp,'index-pack','--stdin','--fix-thin',data=pack).stdout.decode().strip()
 assert read(temp,'rev-parse',head+'^')==base and read(temp,'rev-parse',head+'^{tree}')==meta['clean_tree']
 changed=read(temp,'diff-tree','-r','--no-commit-id','--name-status',base,head)
 assert changed=='A\t'+meta['source_path']
 blob=read(temp,'rev-parse',head+':'+meta['source_path']); assert blob==meta['source_blob']
 raw=git(temp,'cat-file','blob',blob).stdout
 out={'observed':datetime.now(timezone.utc).isoformat(),'base':base,'preloaded_objects':objects,'target_absent_before_index_pack':True,'command':'git index-pack --stdin --fix-thin < clean-parent.pack','exit':0,'stdout':installed,'thin_pack_sha256':sha256(pack).hexdigest(),'recovered_head':head,'recovered_tree':meta['clean_tree'],'diff_tree':changed,'source_blob':blob,'source_sha256':sha256(raw).hexdigest()}
 (here/'pack-replay.json').write_text(json.dumps(out,indent=2)+'\n');print(head,changed,blob)
