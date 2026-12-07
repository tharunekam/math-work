"""Archive previously checked original proof bytes at fixed W117 paths. Data from the archive are never executed."""
import argparse,gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tempfile,zipfile
from pathlib import Path
SCOPE='research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/local-original-211/hosted-149'
BRANCH='research/math-fleet/w117-chunks'
def sha(b):return hashlib.sha256(b).hexdigest()
def check_and_extract(receipt,archive,roster,out):
    expect=receipt['artifact'];assert archive.stat().st_size==expect['bytes']
    with archive.open('rb') as fin:assert hashlib.file_digest(fin,'sha256').hexdigest()==expect['digest'].split(':')[-1]
    rows=receipt['source_rows'];assert len({r['id'] for r in rows})==len(rows)
    assert receipt['source_run']==47711249187
    out.mkdir(parents=True,exist_ok=True);summaries=[]
    with zipfile.ZipFile(archive) as outer:
        names=outer.namelist()
        for r in rows:
            i=r['id'];assert type(i)==int and 0<=i<len(roster)
            basename=str(i)+('.zip' if r['native_complete'] else '.partial.zip')
            match=[n for n in names if n.split('/')[-1]==basename];assert len(match)==1,(basename,match)
            b=outer.read(match[0]);assert len(b)==r['bytes'] and sha(b)==r['sha256']
            with zipfile.ZipFile(io.BytesIO(b)) as inner:
                c=json.loads(inner.read('summary.json'));assert c['id']==i and c['guard']==roster[i]
                assert c['source_sha256']=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
                assert c['complete']==r['native_complete']
                verified=[]
                for k,p in enumerate(c['children']):
                    t=c['order'][k];assert p['pick']==t and p['seed']==c['guard']+[-v for v in c['order'][:k]]+[t]
                    if p['status']!='source_replayed':continue
                    z=inner.read(str(t)+'.u16.gz');assert sha(z)==p['gzip_sha256'];raw=gzip.decompress(z)
                    assert sha(raw)==p['raw_sha256'] and len(raw)==2*p['replay']['nodes'];verified.append([t,p['replay']['nodes'],p['raw_sha256']])
                if c['complete']:assert len(verified)==len(c['children']) and sum(m[1] for m in verified)==r['original_words']
                else:assert len(verified)==r['verified_children']
            (out/basename).write_bytes(b);summaries.append({'id':i,'file':basename,'sha256':r['sha256'],'bytes':len(b),'complete':r['native_complete'],'source_replayed_children':verified})
    (out/'member-readback.json').write_text(json.dumps({'workflow':receipt['source_run'],'job':receipt['job'],'archive':expect,'files':summaries},indent=2)+'\n')
def git(repo,*args):
    return subprocess.check_output(['git','-C',str(repo),*args],text=True).strip()
def publish(repo,out,lane):
    assert re.fullmatch(r'[0-7]',lane)
    destination=Path(SCOPE)/('lane-'+lane)/'checked'
    names=sorted(x.name for x in out.iterdir() if x.is_file())
    assert all(re.fullmatch(r'(?:[0-9]+(?:\.partial)?\.zip|member-readback\.json)',n) for n in names)
    git(repo,'config','user.name','github-actions[bot]')
    git(repo,'config','user.email','41898282+github-actions[bot]@users.noreply.github.com')
    for attempt in range(5):
        git(repo,'fetch','--depth=1','--no-tags','origin','refs/heads/'+BRANCH)
        head=git(repo,'rev-parse','FETCH_HEAD')
        with tempfile.TemporaryDirectory() as td:
            tree=Path(td)/'tree'
            git(repo,'worktree','add','--quiet','--detach','--no-checkout',str(tree),head)
            try:
                git(tree,'read-tree',head)
                for n in names:
                    h=git(tree,'hash-object','-w',str(out/n))
                    prior=git(tree,'ls-tree',head,'--',str(destination/n))
                    if prior and prior.split()[2]!=h:raise RuntimeError('existing source archive differs at '+str(destination/n))
                    git(tree,'update-index','--add','--cacheinfo','100644',h,str(destination/n))
                patched=git(tree,'write-tree','--missing-ok')
                if patched==git(tree,'rev-parse',head+'^{tree}'):
                    print('Verified previously archived bytes at',head,flush=True);return
                commit=git(tree,'commit-tree',patched,'-p',head,'-m','W117 archive independently validated original kernel-search tapes for historical source lane '+lane)
                pushed=subprocess.run(['git','-C',str(repo),'push','--porcelain','origin',commit+':refs/heads/'+BRANCH],capture_output=True,text=True)
                current=git(repo,'ls-remote','origin','refs/heads/'+BRANCH).split()[0]
                if current==commit:print('Published mathematical archive',commit,flush=True);return
                if pushed.returncode==0:
                    git(repo,'fetch','--depth=1','--no-tags','origin','refs/heads/'+BRANCH)
                    for n in names:
                        readback=git(repo,'ls-tree','FETCH_HEAD','--',str(destination/n))
                        assert readback and readback.split()[2]==git(tree,'hash-object',str(out/n))
                    print('Published mathematical archive; later head retains all blobs',commit,flush=True);return
                if current==head:raise RuntimeError(pushed.stderr)
            finally:git(repo,'worktree','remove','--force',str(tree))
    raise RuntimeError('five concurrent normal push races')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('receipt',type=Path);a.add_argument('roster',type=Path);a.add_argument('archive',type=Path);a.add_argument('out',type=Path);a.add_argument('--publish',type=Path);a.add_argument('--lane',choices=list('01234567'),required=True);v=a.parse_args()
    assert hashlib.sha256(v.roster.read_bytes()).hexdigest()=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
    r=json.loads(v.receipt.read_bytes());assert r['artifact']['name']=='w117-149-original-historical-'+v.lane
    check_and_extract(r,v.archive,json.loads(v.roster.read_bytes()),v.out)
    if v.publish:publish(v.publish.resolve(),v.out.resolve(),v.lane)
