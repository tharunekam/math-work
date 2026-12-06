"""Authenticate both completed runs and link their exact physical Boolean premises and kernel objects."""
from pathlib import Path
import hashlib, io, json, os, shutil, sys, tarfile, tempfile, urllib.request, zipfile
code,root,results=map(Path,sys.argv[1:4]);spec=json.loads((code/'lower69/parity24/final-selection.json').read_text());api='https://api.github.com/repos/'+os.environ['GITHUB_REPOSITORY']+'/actions'
def get(url):
    request=urllib.request.Request(url,headers={'Accept':'application/vnd.github+json','User-Agent':'green17-kernel-link'})
    request.add_unredirected_header('Authorization','Bearer '+os.environ['GH_TOKEN'])
    return urllib.request.urlopen(request,timeout=300)
def readjson(url):
    with get(url) as response:return json.load(response)
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def artifacts(run,head):
    info=readjson(f'{api}/runs/{run}')
    assert info['head_sha']==head and info['status']=='completed' and info['conclusion']=='success'
    return {v['name']:v for v in readjson(f'{api}/runs/{run}/artifacts?per_page=100')['artifacts']}
def download(meta,fn):
    with get(meta['archive_download_url']) as stream,fn.open('wb') as out:shutil.copyfileobj(stream,out)
    assert digest(fn)==meta['digest'].split(':')[1] and fn.stat().st_size==meta['size_in_bytes']
def store(name,data):
    assert Path(name).name==name
    p=root/name
    if p.exists():assert hashlib.sha256(data).hexdigest()==digest(p),name
    else:p.write_bytes(data)
    return hashlib.sha256(data).hexdigest()
def unpack(z,entry,check,keep):
    with z.open(entry) as raw,tarfile.open(fileobj=raw,mode='r|xz') as t:
        for item in t:
            name=item.name
            assert item.isfile() and name==Path(name).name
            if not keep(name):continue
            with t.extractfile(item) as f:data=f.read()
            d=store(name,data)
            if check is not None:assert check[name]==d,name
base_run=spec['numeric_run'];geometry_run=spec['geometry_run']
numbers=artifacts(base_run,spec['numeric_source']);geo=artifacts(geometry_run,spec['geometry_source'])
selected=[(numbers['green17-sparse24-base'],'prepare-objects.tar.xz')]
selected += [(numbers[f'green17-sparse24-shard-{i}'],f'shard{i}-objects.tar.xz') for i in range(24)]
selected += [(numbers['green17-sparse24-final-derivation'],'link-objects.tar.xz')]
records=[];counts={};seen_pages=set();seen_facts=set();tmp=Path(tempfile.mkdtemp())
receipt_dir=results/'signed-module-evidence'
receipt_dir.mkdir(exist_ok=True)
def save_receipts(z,item):
    target=receipt_dir/str(item['id'])
    target.mkdir(exist_ok=True)
    for member in z.namelist():
        name=Path(member)
        if member.endswith('/') or name.is_absolute() or '..' in name.parts:continue
        if name.suffix not in {'.json','.log','.txt'}:continue
        if z.getinfo(member).file_size>16777216 and name.suffix!='.log':continue
        if name.name.lower() in {'cache.log','cache-download.log'}:continue
        out=target/name
        out.parent.mkdir(parents=True,exist_ok=True)
        with z.open(member) as src,out.open('wb') as dst:shutil.copyfileobj(src,dst)

for item,member in selected:
    archive=tmp/'download.zip';download(item,archive)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        save_receipts(z,item)
        if member=='prepare-objects.tar.xz':
            manifest=json.loads(z.read('manifest.json'))
            assert (manifest['base'],manifest['all_steps'],manifest['all_hints'],manifest['empty'],manifest['original_inputs_used'])==(34494,141069,6429216,203288,8053)
            unpack(z,'source-24.tar.xz',None,lambda name:name=='Final24.lean')
        checked={}
        for n in z.namelist():
            if not n.endswith('.json'):continue
            j=json.loads(z.read(n))
            if not isinstance(j,dict) or 'object_sha256' not in j:continue
            assert j['returncode']==0 and j['object_sha256'] and j['source_sha256']
            m=j['name'];checked[m+'.olean']=j['object_sha256']
            if m.startswith('BoolSteps'):seen_pages.add(m)
            if m.startswith('BoolFacts'):seen_facts.add(m)
        assert checked
        unpack(z,member,checked,lambda name:name.endswith('.olean'))
        records.append((item['id'],item['digest'],len(checked)))
    archive.unlink()
assert seen_pages=={pg['module'] for pg in manifest['pages']}
assert seen_facts=={f"BoolFacts{pg['page']:04}" for pg in manifest['pages']}
item=geo['green17-sparse24-original'];archive=tmp/'geom.zip';download(item,archive)
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    save_receipts(z,item)
    checked={n:h for h,n in (ln.split() for ln in z.read('module-checksums.txt').decode().splitlines())}
    unpack(z,'original24-receipt.tar.xz',checked,lambda name:name.endswith('.olean'))
    for i in range(126):
        name=f'Original24Part{i:03}.olean'
        assert (root/name).exists() and digest(root/name)==checked[name]
    records.append((item['id'],item['digest'],126))
archive.unlink()
(results/'assembly-record.json').write_text(json.dumps({'signed_archives':records,'proof_modules':len(seen_pages),'fact_modules':len(seen_facts),'original_groups':126,'used_original':8053},indent=2)+'\n')

with tarfile.open(results/'signed-module-evidence.tar.xz','w:xz') as archive:
    archive.add(receipt_dir,arcname='signed-module-evidence')
shutil.rmtree(receipt_dir)

# The originally signed aggregate predates the canonical module-docstring linter.
# Keep the actual proof body intact and record both source digests before checking.
final_source=root/'Final24.lean'
original=final_source.read_bytes()
marker=b'namespace Green17ParityCNF'
assert original.count(marker)==1
if b'/-!' not in original:
    canonical=original.replace(marker,b'/-! Combine all original sparse-even clauses into the 24-red lower bound. -/\n\n'+marker,1)
    final_source.write_bytes(canonical)
(results/'final24-source-binding.json').write_text(json.dumps({'archived':hashlib.sha256(original).hexdigest(),'compiled':digest(final_source)},indent=2)+'\n')
