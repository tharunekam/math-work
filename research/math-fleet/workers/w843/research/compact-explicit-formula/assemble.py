"""Keep the complete canonical namespace blocks defining every explicit-formula dependency."""
from pathlib import Path
from hashlib import sha256,sha1
from collections import Counter
import json,re,sys
D=Path(__file__).resolve().parent
def gid(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def assemble(full, canonical):
 assert gid(full)=='3818e521f3020643138b22193a0210face07fe30'
 assert gid(canonical)=='1ed0f3d4a093f1457941130b286ca4496f2b0c12'
 s=canonical.decode().splitlines(keepends=True);out=full.decode()
 keep=[(1798,2704,'section\n','end\n'),(2705,2915,'section\n','end\n'),(5861,6343,'namespace Ê\n','end Ê\n'),(7939,10145,'section\n','end\n')]
 segments=[]
 for a,b,start,stop in keep:
  assert s[a-1]==start and s[b-1]==stop
  block=''.join(s[a-1:b])
  if a==5861:block='section\n'+block+'end\n'
  segments.append(block)
 start=out.index('section\nnamespace Ä\n')
 stop=out.index('namespace Fleet687.ExplicitSplit\n')
 result=(out[:start]+''.join(segments)+'\n'+out[stop:]).encode()
 prefix=result.decode().split('namespace Fleet687.ExplicitSplit\n')[0]
 namespaces=set(re.findall(r'^namespace ([^\s.]+)',prefix,re.M))
 for char in ['Ä','É','Ë','Ì']:
  assert not re.search(r'(?<!\w)'+char+r'(?!\w)',prefix),char
 assert namespaces=={'Å','Æ','Ç','È','Ê','Á','Ã','À','Í','Â'},sorted(namespaces)
 assert result.count(b'theorem OMA.solution')==1
 return result
if __name__=='__main__':
 full,canonical,out=map(Path,sys.argv[1:])
 res=assemble(full.read_bytes(),canonical.read_bytes());out.write_bytes(res)
 print(json.dumps({'bytes':len(res),'git_blob':gid(res),'sha256':sha256(res).hexdigest()}))
