"""Bind the seven independent ordinary-kernel artifacts to their authenticated GitHub digests."""
import hashlib,io,json,os,pathlib,sys,tarfile,urllib.request,urllib.parse,zipfile
root=pathlib.Path(sys.argv[1]);logs=pathlib.Path(sys.argv[2]);repo=os.environ['GITHUB_REPOSITORY'];run=os.environ['GITHUB_RUN_ID']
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
expected={'7913','8813','9713','6914','7814','8714','9614'};seen={}
for artifact in data:
    tag=artifact['name'].removeprefix('green17-cap84-')
    if tag not in expected:continue
    assert tag not in seen
    raw=get(f"https://api.github.com/repos/{repo}/actions/artifacts/{artifact['id']}/zip");digest=hashlib.sha256(raw).hexdigest()
    assert len(raw)==artifact['size_in_bytes'] and 'sha256:'+digest==artifact['digest']
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None
        order=z.read('module-order.txt').decode().splitlines()
        assert order[-1]=='TripleCase'+tag
        hashes=dict((n,h) for h,n in (x.split() for x in z.read('hashes.txt').decode().splitlines()))
        common=dict((n,h) for h,n in (x.split() for x in z.read('common-hashes.txt').decode().splitlines()))
        assert all(hashlib.sha256((root/n).read_bytes()).hexdigest()==h for n,h in common.items())
        assert set(hashes)=={m+s for m in order for s in ('.lean','.olean')}
        with z.open('objects-and-sources.tar.xz') as s,tarfile.open(fileobj=s,mode='r|xz') as t:
            extracted=set()
            for f in t:
                assert f.isfile() and f.name in hashes and f.name not in extracted
                with t.extractfile(f) as content: out=content.read()
                assert hashlib.sha256(out).hexdigest()==hashes[f.name]
                (root/f.name).write_bytes(out);extracted.add(f.name)
            assert extracted==set(hashes)
        manifest=json.loads(z.read('quota-manifest.json'))
        assert ''.join(map(str,manifest['quota']))==tag
        seen[tag]={'artifact':artifact['id'],'sha256':digest,'modules':len(order),'root_object':hashes[order[-1]+'.olean'],'nodes':manifest['nodes'],'ground_subclaims':manifest['ground_subclaims']}
assert set(seen)==expected
(logs/'seven-cases.json').write_text(json.dumps(seen,indent=2)+'\n');print(seen)
