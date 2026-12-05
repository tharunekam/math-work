"""Bind the seven independent ordinary-kernel artifacts to their authenticated GitHub digests."""
import hashlib,io,json,os,pathlib,sys,tarfile,urllib.request,urllib.parse,zipfile
root=pathlib.Path(sys.argv[1]);logs=pathlib.Path(sys.argv[2]);repo=os.environ['GITHUB_REPOSITORY'];run=os.environ['GITHUB_RUN_ID'];wanted=sys.argv[3:];logs.mkdir(exist_ok=True,parents=True)
class ArchiveRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        target=super().redirect_request(req,fp,code,msg,headers,newurl)
        if target is not None and urllib.parse.urlsplit(req.full_url).netloc!=urllib.parse.urlsplit(newurl).netloc:
            target.remove_header('Authorization')
        return target
opener=urllib.request.build_opener(ArchiveRedirect)
def get(url):
    req=urllib.request.Request(url,headers={'Authorization':'Bearer '+os.environ['ACTIONS_TOKEN'],'Accept':'application/vnd.github+json'})
    with opener.open(req,timeout=120) as r:return r.read()
data=json.loads(get(f'https://api.github.com/repos/{repo}/actions/runs/{run}/artifacts?per_page=100'))['artifacts']
seen={}
for a in data:
 name=a['name']
 if name not in wanted:continue
 assert name not in seen
 raw=get(f"https://api.github.com/repos/{repo}/actions/artifacts/{a['id']}/zip");dg=hashlib.sha256(raw).hexdigest()
 assert len(raw)==a['size_in_bytes'] and 'sha256:'+dg==a['digest']
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  assert z.testzip() is None
  hashes=json.loads(z.read('source-and-object93.json'));checks=json.loads(z.read('checked93.json'))
  assert all(c['exit']==0 and not c['issues'] and hashes[c['module']+'.lean']==c['source'] and hashes[c['module']+'.olean']==c['object'] for c in checks)
  with z.open('proof93.tar.xz') as stream,tarfile.open(fileobj=stream,mode='r|xz') as tar:
   files=set()
   for entry in tar:
    assert entry.isfile() and pathlib.PurePosixPath(entry.name).name==entry.name and entry.name in hashes and entry.name not in files
    out=tar.extractfile(entry).read();assert hashlib.sha256(out).hexdigest()==hashes[entry.name]
    dest=root/entry.name
    if dest.exists():assert hashlib.sha256(dest.read_bytes()).hexdigest()==hashes[entry.name],entry.name
    else:dest.write_bytes(out)
    files.add(entry.name)
   assert files==set(hashes)
  seen[name]={'artifact':a['id'],'sha256':dg,'modules':len(checks),'checked':[c['module'] for c in checks]}
assert set(seen)==set(wanted)
(logs/('linked-'+wanted[0]+'.json')).write_text(json.dumps(seen,indent=2)+'\n');print(seen)
