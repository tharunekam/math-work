"""Authenticate the 34 original regional kernel objects produced by the current numeric matrix."""
from pathlib import Path
import hashlib,io,json,os,shutil,sys,tarfile,urllib.request,zipfile
target,out=map(Path,sys.argv[1:3])
repo=os.environ['GITHUB_REPOSITORY'];run=os.environ['GITHUB_RUN_ID'];head=os.environ['GITHUB_SHA']
api='https://api.github.com/repos/'+repo+'/actions'
def openurl(url):
    r=urllib.request.Request(url,headers={'User-Agent':'green17-physical-link','Accept':'application/vnd.github+json'})
    r.add_unredirected_header('Authorization','Bearer '+os.environ['GH_TOKEN'])
    return urllib.request.urlopen(r,timeout=300)
with openurl(f'{api}/runs/{run}/artifacts?per_page=100') as f:artifacts=json.load(f)['artifacts']
index={a['name']:a for a in artifacts};records=[]
for off in range(1,18):
    item=index[f'leading-two-offset-{off}'];assert item['workflow_run']['head_sha']==head
    temp=out/'download.zip'
    with openurl(item['archive_download_url']) as src,temp.open('wb') as dst:shutil.copyfileobj(src,dst)
    with temp.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==item['digest'].split(':')[1]
    assert temp.stat().st_size==item['size_in_bytes']
    with zipfile.ZipFile(temp) as z:
        assert z.testzip() is None
        expected={};cases=[]
        for a in [16,15]:
            b=a+17;c=b+off;label=f'{a}-{b}-{c}';sig=json.loads(z.read(label+'/result.json'))
            assert sig['known']==[a,b,c]
            for line in z.read(label+'/files.sha256').decode().splitlines():
                h,name=line.split();expected[name]=h
            pf=f'ProofExternalCase{a}X{b}X{c}'
            log=z.read(label+'/'+pf+'.log').decode()
            assert '.checked' in log and 'sorryAx' not in log and 'ofReduceBool' not in log
            (out/(pf+'.log')).write_text(log)
            cases.append(sig)
        got=set()
        with z.open('kernel-roots.tar.xz') as raw,tarfile.open(fileobj=raw,mode='r|xz') as t:
            for member in t:
                if member.isdir():continue
                name=member.name.removeprefix('./');assert member.isfile() and Path(name).name==name and name in expected
                with t.extractfile(member) as f:data=f.read()
                assert hashlib.sha256(data).hexdigest()==expected[name]
                (target/name).write_bytes(data);got.add(name)
        assert got==set(expected) and len(got)==8
        records.append({'artifact':item['id'],'digest':item['digest'],'cases':cases,'objects':expected})
    temp.unlink()
(out/'signed-leading-assembly.json').write_text(json.dumps(records,indent=2)+'\n')
