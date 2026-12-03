from pathlib import Path
import urllib.request,json,datetime
p=Path(__file__).resolve().parent;entries=json.loads((p/'pr-heads-updated.json').read_bytes())
miss=[n for n,v in entries.items() if 'error' in v]
def pkt(s):
 b=s.encode()+b'\n';return ('%04x'%(4+len(b))).encode()+b
body=pkt('command=ls-refs')+b'0001'+b''.join(pkt('ref-prefix refs/pull/'+n+'/head') for n in miss)+b'0000'
u='https://github.com/lefttosolve2/open-math-agents.git/git-upload-pack';r=urllib.request.Request(u,data=body,headers={'User-Agent':'git/2.48.1','Git-Protocol':'version=2','Content-Type':'application/x-git-upload-pack-request','Accept':'application/x-git-upload-pack-result'})
with urllib.request.urlopen(r,timeout=22) as res:raw=res.read(1000001)
assert len(raw)<=1000000;pos=0;found={}
while pos<len(raw):
 l=int(raw[pos:pos+4],16);pos+=4
 if l<4:continue
 line=raw[pos:pos+l-4].decode().strip();pos+=l-4;sha,ref,*others=line.split()
 if ref.startswith('refs/pull/'):found[ref.split('/')[2]]=sha
(p/'unresolved-refs.json').write_text(json.dumps({'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'requested':miss,'advertised':found,'not_advertised':sorted(set(miss)-set(found))},indent=2)+'\n');print(found,'unadvertised',set(miss)-set(found))
