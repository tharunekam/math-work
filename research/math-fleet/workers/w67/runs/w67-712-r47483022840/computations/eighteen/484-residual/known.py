"""Regenerate the saturated subrosters of the published W67 exchange components."""
from pathlib import Path
import gzip,hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
base=P.parent
if len(sys.argv)>1:
 repository=sys.argv[1]
elif (base/'workstore.git').is_dir():
 repository=str(base/'workstore.git')
else:
 repository=subprocess.check_output(['git','rev-parse','--absolute-git-dir'],text=True).strip()
blobs={'repeated':'5babb9d9c0c33a2d8198e511813d7b8a7dfeb01f','selected':'b1a1f098a7e8226c2af5bab3b2843253bec565df','residual':'147f74a7713b79ee1b19a599e153a61480db199b'}
def read(k):return subprocess.check_output(['git','--git-dir='+str(repository),'cat-file','blob',blobs[k]])
repeat=gzip.decompress(read('repeated'));ix=json.loads(read('selected'));rest=read('residual')
assert len(repeat)==21357*102 and len(ix)==len(set(ix))==5486 and len(rest)==3685*102
for raw,indices in [(repeat,ix),(rest,range(3685))]:
 for i in indices:
  v=int.from_bytes(raw[102*i:102*i+102],'little')
  assert v.bit_count()==484
  print(format(v,'0816b')[::-1])
