"""Combine the two original positive proofs with the blue/blue remainder under their exact common prefix."""
from pathlib import Path
from array import array
import hashlib,gzip,json,struct,subprocess,tempfile,sys,time
D=Path(__file__).resolve().parent
R=D.parents[3]
CNF=R/'input/inputs/formula.cnf'
sha=lambda b:hashlib.sha256(b).hexdigest()
p196,p187,pbb=[json.loads((D/name).read_bytes()) for name in ('196.json','187.json','both-blue.json')]
prefix=p196['prefix']
assert p187['prefix']==pbb['prefix']==prefix
assert p196['guard']==prefix+[196] and p187['guard']==prefix+[187] and pbb['guard']==prefix+[-196,-187]
def raw(filename,proof):
 b=gzip.decompress((D/filename).read_bytes())
 assert sha(b)==proof['raw_sha256'] and len(b)==2*proof['independent']['operations'] and proof['independent']['verified']
 return b
left=raw('196.ptree.gz',p196);right=raw('187.ptree.gz',p187);bb=raw('both-blue.ptree.gz',pbb)
assert sys.byteorder=='little'
def restrict_196(b):
 ops=memoryview(b).cast('H');starts=array('I')
 for i,v in enumerate(ops):
  if not v:starts.append(i)
  else:
   assert 1<=v<=278 and i>=2 and starts[i-1]>0
   starts.append(starts[starts[i-1]-1])
 assert starts[-1]==0
 acc=array('H');split_hits=0
 def rec(i):
  nonlocal split_hits
  pivot=ops[i]
  if not pivot:acc.append(0);return
  true=starts[i-1]-1;false=i-1
  if pivot==196:split_hits+=1;rec(false);return
  rec(true);rec(false);acc.append(pivot)
 rec(len(ops)-1);return acc.tobytes(),split_hits
restricted,n=restrict_196(right)
joined=left+restricted+bb+struct.pack('<HH',187,196)
assert sha(CNF.read_bytes())==p196['formula_sha256']
with tempfile.TemporaryDirectory(dir='/dev/shm') as td:
 t=Path(td)/'all.postfix';t.write_bytes(joined)
 before=time.monotonic()
 audit=json.loads(subprocess.check_output([str(R/'checked_tree'),str(CNF),str(t),*map(str,prefix)],text=True))
 assert audit['verified'] and 2*audit['operations']==len(joined)
 checked_seconds=round(time.monotonic()-before,3)
gz=gzip.compress(joined,6,mtime=0);(D/'entire-25-prefix.ptree.gz').write_bytes(gz)
info=dict(guard=prefix,all_canonical_ids=p196['all_prefix_ids'],original_cnf_sha256=sha(CNF.read_bytes()),source_child_sha256={k:v['raw_sha256'] for k,v in zip(['196_red','187_red','both_blue'],[p196,p187,pbb])},elided_196_nodes_in_187_tree=n,raw_187_operations=len(right)//2,restricted_187_operations=len(restricted)//2,independent_original_replay=audit,replay_seconds=checked_seconds,raw_sha256=sha(joined),compressed_sha256=sha(gz),compressed_bytes=len(gz),lean_complete=False)
(D/'entire-25-prefix.json').write_text(json.dumps(info,indent=2)+'\n');print(json.dumps(info),flush=True)
