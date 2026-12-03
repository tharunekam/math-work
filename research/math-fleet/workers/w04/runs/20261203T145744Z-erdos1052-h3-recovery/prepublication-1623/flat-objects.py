from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import datetime,subprocess,tempfile,json,os,urllib.request
p=Path(__file__).resolve().parent;scope=json.loads((p/'pr-delta-inspection.json').read_bytes())['scope'];allrecs=json.loads((p/'pr-local-union.json').read_bytes())['records'];need={n:v for n,v in allrecs.items() if v.get('unresolved')}
# Observe multiple public advertised heads in one transport negotiation; fetch commits and trees only.
def pkt(s):
 b=s.encode()+b'\n';return ('%04x'%(len(b)+4)).encode()+b
def fetch(repo,vs):
 body=pkt('command=fetch')+b'0001'+pkt('no-progress')+pkt('ofs-delta')+pkt('deepen 1')+pkt('filter blob:none')+b''.join(pkt('want '+h) for h in vs)+pkt('done')+b'0000'
 r=urllib.request.Request('https://github.com/lefttosolve2/open-math-agents.git/git-upload-pack',data=body,headers={'User-Agent':'git/2.48.1','Git-Protocol':'version=2','Content-Type':'application/x-git-upload-pack-request','Accept':'application/x-git-upload-pack-result'})
 with urllib.request.urlopen(r,timeout=75) as f:raw=f.read(85000001)
 assert len(raw)<=85000000;pos=0;pack=bytearray()
 while pos<len(raw):
  n=int(raw[pos:pos+4],16);pos+=4
  if n<4:continue
  b=raw[pos:pos+n-4];pos+=n-4
  if b[:1]==b'\1':pack.extend(b[1:])
  if b.startswith((b'ERR ',b'\3')):raise ValueError(repr(b[:120]))
 assert pack[:4]==b'PACK';subprocess.run(['git','-C',str(repo),'index-pack','--stdin'],input=bytes(pack),capture_output=True,check=True);return len(pack)
out={}
with tempfile.TemporaryDirectory(prefix='w04-delta-prpack-') as td:
 subprocess.run(['git','-C',td,'init','--bare','--quiet'],check=True)
 try:
  out['packbytes']=fetch(td,[v['head'] for v in need.values()]);out['records']={}
  for n,v in need.items():
   cp=subprocess.run(['git','-c','protocol.allow=never','-C',td,'ls-tree','-r',v['head'],'--',*scope],capture_output=True,env=dict(os.environ,GIT_NO_LAZY_FETCH='1'),check=True)
   out['records'][n]={'method':'complete immutable PR head tree from batch Git pack','head':v['head'],'hits':cp.stdout.decode().splitlines()}
 except Exception as e:out['remote_error']=str(e)
out['at']=datetime.datetime.now(datetime.timezone.utc).isoformat();(p/'batch-prpack.json').write_text(json.dumps(out,indent=2)+'\n');print({k:len(v) if k=='records' else v for k,v in out.items()})
