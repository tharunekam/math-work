from pathlib import Path
import re,json,tempfile,subprocess,urllib.request,time,collections,hashlib,os,datetime
p=Path(__file__).resolve().parent
source=(p/'compose-closure.py').read_text().split('while True:')[0];exec(source)
allnames=list(d['proof_path_blobs']); real={}; evidence={}; repo=p.parent/'local-candidate-v2/checkout';missing={}
def hypoth(v,src):
 oid=fam['reductions/'+v+'.lean']; assert hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest()==oid
 # Match canonical declaration headers, stripping Lean nested and single-line comments as in the stock linter.
 s=src.decode();out=[];depth=i=0
 while i<len(s):
  if s.startswith('/-',i):depth+=1;i+=2
  elif depth and s.startswith('-/',i):depth-=1;i+=2
  elif not depth and s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   if not depth:out.append(s[i])
   i+=1
 assert depth==0
 hs={int(i) for i in re.findall(r'^def\s+H([1-9])\s*:\s*Prop\s*:=',''.join(out),re.M)}
 assert hs==set(range(1,len(hs)+1)) and 2<=len(hs)<=4 and required[v]<=hs,(v,hs,required[v])
 return hs
def fix():
 proofnodes={q:None for q in proofs};after=True
 while after:
  after=False
  for red in sorted(reductions):
   parent=red.rsplit('.R',1)[0]; hs=real.get(red,required[red])
   if parent not in proofnodes and all(red+'.H'+str(i) in proofnodes for i in hs):proofnodes[parent]=red;after=True
 return proofnodes
def witness(v,nodes,seen):
 if v not in nodes or not nodes[v]:return
 red=nodes[v]
 if red in seen:return
 seen.add(red)
 for i in real.get(red,required[red]):witness(red+'.H'+str(i),nodes,seen)
def native_wants(repo,oids):
 def pkt(s):
  b=s.encode()+b'\n';return ('%04x'%(len(b)+4)).encode()+b
 body=pkt('command=fetch')+b'0001'+pkt('no-progress')+pkt('ofs-delta')+b''.join(pkt('want '+oid) for oid in oids)+pkt('done')+b'0000'
 req=urllib.request.Request('https://github.com/lefttosolve2/open-math-agents.git/git-upload-pack',data=body,headers={'User-Agent':'git/2.48.1','Git-Protocol':'version=2','Content-Type':'application/x-git-upload-pack-request','Accept':'application/x-git-upload-pack-result'})
 with urllib.request.urlopen(req,timeout=25) as r:raw=r.read(30_000_001)
 assert len(raw)<=30_000_000;pos=0;pack=bytearray()
 while pos<len(raw):
  n=int(raw[pos:pos+4],16);pos+=4
  if n<4:continue
  b=raw[pos:pos+n-4];pos+=n-4
  if b[:1]==b'\1':pack.extend(b[1:])
  if b.startswith((b'ERR ',b'\3')):raise RuntimeError(b[:110])
 assert pack[:4]==b'PACK'
 subprocess.run(['git','-C',str(repo),'index-pack','--stdin'],input=bytes(pack),capture_output=True,check=True)
with tempfile.TemporaryDirectory(prefix='w04-prereq-closure-') as t:
 temp=Path(t);subprocess.run(['git','-C',t,'init','--quiet','--bare'],check=True);(temp/'objects/info/alternates').write_text(str((repo/'.git/objects').resolve())+'\n')
 def blob(v):
  oid=fam['reductions/'+v+'.lean'];r=subprocess.run(['git','-c','protocol.allow=never','-C',t,'cat-file','blob',oid],capture_output=True,env=dict(os.environ,GIT_NO_LAZY_FETCH='1'));return None if r.returncode else r.stdout
 for iteration in range(32):
  nodes=fix();need=set()
  for n in allnames:witness(n,nodes,need)
  todo=sorted(need-set(real))
  if not todo:break
  print('round',iteration,'witness reduction source count',len(todo),flush=True)
  if len(todo)>160:break
  for k in range(0,len(todo),12):
   vs=todo[k:k+12]; absent=[fam['reductions/'+v+'.lean'] for v in vs if blob(v) is None]
   if absent:
    try:native_wants(temp,absent)
    except Exception as e:print('backend failure',str(e)[:120],flush=True)
   for v in vs:
    raw=blob(v)
    if raw is None:missing[v]='unresolved immutable blob';continue
    try:
     hs=hypoth(v,raw);real[v]=hs;evidence[v]={'blob':fam['reductions/'+v+'.lean'],'required_children':sorted(hs)}
    except Exception as e:missing[v]=str(e)[:120]
  if any(v in missing for v in todo):break
 nodes=fix();res={}
 for n in allnames:
  seen=set();witness(n,nodes,seen);res[n]={'in_upper_bound':n in nodes,'complete_canonical_witness':n in nodes and not (seen-set(real)),'unverified_witness_modules':sorted(seen-set(real))}
out={'canonical':d['canonical'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verified_reductions':evidence,'unavailable':missing,'nodes':res}
(p/'specific-reduction-closure.json').write_text(json.dumps(out,indent=2)+'\n');print('terminal',len(real),[(k,v['in_upper_bound'],v['complete_canonical_witness'],len(v['unverified_witness_modules'])) for k,v in res.items()])
