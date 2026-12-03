from pathlib import Path
import urllib.request,subprocess,json,os,tempfile,hashlib,datetime
def git(repo,*args,data=None,check=True):
 return subprocess.run(['git','-c','protocol.allow=never','-C',str(repo),*args],input=data,capture_output=True,check=check,env=dict(os.environ,GIT_NO_LAZY_FETCH='1'))
def tree_fetch(repo,remote,oid):
 def frame(x):
  v=x.encode()+b'\n';return ('%04x'%(len(v)+4)).encode()+v
 body=frame('command=fetch')+b'0001'+frame('no-progress')+frame('ofs-delta')+frame('deepen 1')+frame('filter blob:none')+frame('want '+oid)+frame('done')+b'0000'
 u='https://github.com/'+remote+'.git/git-upload-pack';req=urllib.request.Request(u,data=body,headers={'User-Agent':'git/2.48.1','Git-Protocol':'version=2','Content-Type':'application/x-git-upload-pack-request','Accept':'application/x-git-upload-pack-result'})
 with urllib.request.urlopen(req,timeout=24) as r:raw=r.read(24_000_001)
 assert len(raw)<24_000_001; pos=0; pack=bytearray()
 while pos<len(raw):
  n=int(raw[pos:pos+4],16);pos+=4
  if n<4:continue
  data=raw[pos:pos+n-4];pos+=n-4
  if data[:1]==b'\1':pack.extend(data[1:])
  if data.startswith((b'ERR ',b'\3')):raise RuntimeError(data.decode(errors='replace')[:140])
 assert pack.startswith(b'PACK')
 git(repo,'index-pack','--stdin',data=bytes(pack));return hashlib.sha256(pack).hexdigest()
