"""Observe signed receipt 38154 and prepare a hash-bound W113 part-002 handoff."""
import argparse
import base64
import datetime as dt
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from urllib.error import HTTPError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

HERE=Path(__file__).resolve().parent
EARLY=HERE.parent
CLEAN=EARLY.parent / 'clean-batches'
sys.path.insert(0,str(CLEAN))
import clean_batch as cb

PART='part-002'
BRANCH='batch/erdos128-vega13-light-part-002-74156ba01bd3'
WBRANCH='research/math-fleet/w113'
WORK='tharunekam/math-work'
UP=cb.UPSTREAM
FK=cb.FORK
REG='ff7880f0e8bb40f0382e01675fa9de77b3ecf2b9'
PKT='6109a59a6f11a678521fa98fdebfed84adda5c8cbf6d9e903b6f80be67269f25'
IDX='06cfcb053b70d38314ffab3b05620a73bd188bd554c0033fe93749c2c54e8781'
ROOT='reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.lean'
BLOB='5faaf8931f07309f938fdb2b4502770e2bfb41fe'
SUB='bc99e72730dad4652fd1141d'
ENTRY='8d6af48a7e6b0d31afe830c3a99f16cf88ac8d24cbd45f206eaf4892a7f775e8'
INDEX=cb.WORKER+'/release/early-dependency/part-002-index.json'
DEST=cb.WORKER+'/release/early-dependency/part-002-handoff/'
MARK=cb.REQUESTS+PART+'.json'
SITE='https://lefttosolve.com/api/'
need=cb.need

def timestamp():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def request(url, body=None, method=None, missing=False):
    headers={'User-Agent':'W113-part-002-handoff','Accept':'application/json'}
    if url.startswith('https://api.github.com/'):
        headers['X-GitHub-Api-Version']='2022-11-28'
        if os.getenv('GH_TOKEN'):headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
    if body is not None: headers['Content-Type']='application/json'
    req=Request(url,headers=headers,data=None if body is None else json.dumps(body).encode(),method=method)
    for n in range(4):
        try:
            with urlopen(req,timeout=90) as response:
                return json.load(response)
        except HTTPError as e:
            if e.code==404 and missing:return None
            if e.code not in (429,500,502,503,504) or n==3:raise
        except (TimeoutError,ConnectionError):
            if n==3:raise
        time.sleep(2**(n+1))

def api(repo,path,**kw):
    return request('https://api.github.com/repos/'+repo+'/'+path,**kw)

def resolve(repo,branch,missing=False):
    record=api(repo,'git/ref/heads/'+branch,missing=missing)
    if record is None:return None
    need(record['ref']=='refs/heads/'+branch and record['object']['type']=='commit','wrong remote reference')
    return record['object']['sha']

def content(repo,ref,path,missing=False):
    return api(repo,'contents/'+quote(path)+'?'+urlencode({'ref':ref}),missing=missing)

def raw_content(obj):
    data=base64.b64decode(obj['content'])
    need(obj['type']=='file' and cb.git_blob(data)==obj['sha'],'contents API blob mismatch')
    return data

def read_receipt():
    filing=request(SITE+'submissions/'+SUB)
    page=request(SITE+'receipts?after=38153&limit=1')
    public=next(r for r in page['receipts'] if r['seq']==38154)
    need(public['entryHash']==ENTRY and hashlib.sha256(public['line'].encode()).hexdigest()==ENTRY,
         'signed receipt chain changed')
    row=next(x for x in filing['receipts'] if x['seq']==38154)
    # Some log views contain only the append-only line and hash. The mutable state is in the submission.
    public={**public,'submission':'/api/submissions/'+SUB,'state':row['state']}
    spec=importlib.util.spec_from_file_location('root_signature',EARLY/'site/verify.py')
    site=importlib.util.module_from_spec(spec);spec.loader.exec_module(site)
    docs=site.verify(filing,public,(EARLY/'site/github-public-keys').read_text(),(EARLY/'upstream-files'/ROOT).read_bytes())
    need(docs['receipt']==38154 and docs['git_blob']==BLOB and docs['source_path']==ROOT,'wrong root receipt')
    return {'seq':38154,'submission':SUB,'state':row['state'],'entry_hash':ENTRY,'manifest_sha256':docs['manifest_sha256'],
            'signature_digest':docs['signature_digest'],'github_key_verification':docs['github_key_verification']}

def canonical():
    receipt=read_receipt()
    main=resolve(UP,'main')
    item=content(UP,main,ROOT,missing=True)
    if item is not None:
        need(item['sha']==BLOB and cb.git_blob(raw_content(item))==BLOB,'the canonical prerequisite has different bytes')
    return {'checked_at':timestamp(),'main':main,'root':ROOT,'root_blob':item['sha'] if item else None,'receipt':receipt}

def collision(path, targets):
    if path in targets:return path
    base=Path(path).stem
    kind=path.split('/',1)[0]
    if kind not in ('proofs','reductions') or not path.endswith('.lean'):return None
    if kind=='reductions':
        base=re.sub(r'\.R[1-9][0-9]*$','',base)
    for target in targets:
        goal=Path(target).stem
        if target.startswith('reductions/'):goal=goal.rsplit('.',1)[0]
        if base==goal or (kind=='proofs' and goal.startswith(base+'.')):return target
    return None

def site_priority(targets):
    # The pending index excludes the given handle. Two distinct exclusions include our other branches.
    results=[]
    groups=list(targets)
    ancestors={f'proofs/{".".join(Path(p).stem.split(".")[:j+1])}.lean' for p in targets for j,seg in enumerate(Path(p).stem.split('.')) if j>=2 and seg.startswith('H')}
    groups=sorted(set(groups)|ancestors)
    for start in range(0,len(groups),15):
        subset=groups[start:start+15]
        for route,excluded in (('queue',None),('pending','tharunekam'),('pending','lefttosolve2')):
            args={'view':'earliest','paths':','.join(subset)}
            if excluded:args['by']=excluded
            u=SITE+route+'?'+urlencode(args);doc=request(u)
            need(isinstance(doc.get('earliest'),dict) and (route!='queue' or doc.get('live') is True),'priority index is unavailable: '+route)
            hits=doc['earliest']
            need(not hits,'earlier '+route+' filing: '+json.dumps(hits,sort_keys=True)[:2500])
            results.append({'index':route,'excluded':excluded,'paths':subset,'as_of':doc.get('asOf'),'hits':hits})
    return results

def graphql(query,variables):
    reply=request('https://api.github.com/graphql',{'query':query,'variables':variables})
    need(not reply.get('errors') and reply.get('data'), 'GitHub PR-file census failed: '+str(reply.get('errors'))[:500])
    return reply['data']

PR_FIELDS='id number headRefOid updatedAt baseRefName changedFiles files(first:100){nodes{path} pageInfo{hasNextPage endCursor}}'
COLLECT='''query($cursor:String,$count:Int!,$order:IssueOrder!){
 repository(owner:"lefttosolve2",name:"open-math-agents"){pullRequests(first:$count,after:$cursor,states:[OPEN],
 baseRefName:"main",orderBy:$order) {nodes{FIELDS} pageInfo{hasNextPage endCursor}}}}'''.replace('FIELDS',PR_FIELDS)
MORE='''query($id:ID!,$cursor:String!){node(id:$id){... on PullRequest{
 headRefOid changedFiles files(first:100,after:$cursor){nodes{path} pageInfo{hasNextPage endCursor}}}}}'''

def census(targets,since=None):
    started=timestamp()
    seen={};memo={}
    def read_pr(p):
        pair=(p['number'],p['headRefOid'])
        need(p['headRefOid'] and cb.SHA.fullmatch(p['headRefOid']),'missing immutable PR head')
        if pair in memo:return
        need(p['baseRefName']=='main','wrong PR target')
        files=p['files']; paths=[]
        while True:
            paths.extend(r['path'] for r in files['nodes'])
            if not files['pageInfo']['hasNextPage']:break
            extra=graphql(MORE,{'id':p['id'],'cursor':files['pageInfo']['endCursor']})['node']
            need(extra and extra['headRefOid']==p['headRefOid'] and extra['changedFiles']==p['changedFiles'],'PR changed during scan')
            files=extra['files']
        need(len(paths)==len(set(paths))==p['changedFiles'],'incomplete changed-file inventory for PR '+str(p['number']))
        conflicts={path:collision(path,targets) for path in paths if collision(path,targets)}
        need(not conflicts,'existing open PR '+str(p['number'])+' overlaps '+json.dumps(conflicts))
        seen[p['number']]={'head':p['headRefOid'],'changed_files':len(paths),'paths_sha256':cb.digest(json.dumps(sorted(paths),separators=(',',':')).encode())}
        memo[pair]=True
    def pages(order,direction,cutoff):
        cursor=None;n=40;pages=0
        while True:
            try:
                conn=graphql(COLLECT,{'cursor':cursor,'count':n,'order':{'field':order,'direction':direction}})['repository']['pullRequests']
            except (HTTPError,TimeoutError,ValueError):
                if n<=5:raise
                n=max(5,n//2);continue
            pages+=1
            for p in conn['nodes']:
                if cutoff and p['updatedAt']<cutoff:return pages
                read_pr(p)
            if not conn['pageInfo']['hasNextPage']:return pages
            cursor=conn['pageInfo']['endCursor']
    # Creation order is stable throughout full pagination. Recheck every PR updated during this pass.
    first=pages('CREATED_AT','ASC',None) if since is None else 0
    floor=(since or started).split('.')[0]+'Z'
    last=pages('UPDATED_AT','DESC',floor)
    ledger=json.dumps(seen,sort_keys=True,separators=(',',':')).encode()
    return {'started':started,'finished':timestamp(),'open_pr_heads_observed':len(seen),'distinct_heads':len(memo),'initial_pages':first,
            'delta_pages':last,'file_count':sum(r['changed_files'] for r in seen.values()),'ledger_sha256':cb.digest(ledger)},ledger

def registration(plan,registered):
    index=registered/INDEX
    m={'part':PART,'branch':BRANCH,'registration_commit':REG,'registration_index':INDEX,
       'index_sha256':IDX,'packet_sha256':PKT,'plan_commit':cb.PLAN,'fork':FK,'schema':1}
    batch,files=cb.read_plan(plan,m)
    need(cb.git(registered,'rev-parse','HEAD').decode().strip()==REG and batch['requires_paths']==[ROOT] and batch['after']==['part-001'],'wrong source or dependency')
    need(cb.git_blob(index.read_bytes())==cb.git(registered,'rev-parse',REG+':'+INDEX).decode().strip(),'unbound index')
    idx=cb.registration(m,batch,files,index)
    packet=index.with_name(PART+'.tar.xz')
    need(idx['packet']['git_blob']==cb.git(registered,'rev-parse',REG+':'+str(Path(INDEX).with_name(packet.name))).decode().strip(),'unbound packet')
    with tarfile.open(packet,'r:xz') as tar:
        sources={p:tar.extractfile('sources/'+p).read() for p in batch['paths']}
    return m,batch,files,idx,sources

def git(repo,*args,data=None,env=None):
    return subprocess.check_output(['git','-C',str(repo),*args],input=data,env=env)

def new_repo(repo):
    repo.mkdir(parents=True,exist_ok=True)
    git(repo,'init','--quiet')
    git(repo,'remote','add','origin','https://github.com/'+UP+'.git')
    git(repo,'config','remote.origin.promisor','true')
    git(repo,'config','remote.origin.partialclonefilter','blob:none')

def fetch(repo,ref):
    git(repo,'-c','protocol.version=2','fetch','--quiet','--no-tags','--depth=1','--filter=blob:none','origin',ref)

def exact_tree(repo,ref,targets):
    hits={}
    for kind in ('proofs','reductions'):
        items=git(repo,'ls-tree','-z',ref+':'+kind)
        for row in items.split(b'\0'):
            if not row:continue
            info,f=row.split(b'\t',1);p=kind+'/'+f.decode()
            if collision(p,targets):hits[p]=info.split()[2].decode()
    need(not hits,'canonical main already contains competing target '+str(hits))
    return git(repo,'rev-parse',ref+':'+ROOT).decode().strip()==BLOB

def make_bundle(repo,base,out,m,batch,files,idx,sources):
    targets=batch['paths'];need(exact_tree(repo,base,targets),'required canonical blob missing')
    sparse=set(targets)|set(cb.stock.FILES)|{p for t in targets for p in cb.reductions(t)}
    git(repo,'sparse-checkout','set','--no-cone','--stdin',data=''.join('/'+p+'\n' for p in sorted(sparse)).encode())
    git(repo,'checkout','--quiet','--detach',base)
    for p,data in sources.items():
        path=repo/p;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    git(repo,'add','--',*targets)
    tree=git(repo,'write-tree').decode().strip()
    stamp=int(git(repo,'show','-s','--format=%ct',base))+1
    env=dict(os.environ,GIT_AUTHOR_NAME='tharunekam',GIT_COMMITTER_NAME='tharunekam',GIT_AUTHOR_EMAIL='tharunekam@users.noreply.github.com',
             GIT_COMMITTER_EMAIL='tharunekam@users.noreply.github.com',GIT_AUTHOR_DATE=f'{stamp} +0000',GIT_COMMITTER_DATE=f'{stamp} +0000')
    head=git(repo,'commit-tree',tree,'-p',base,data=b'Add the four pentagon-light reductions and twelve child proofs for Erdos128\n',env=env).decode().strip()
    git(repo,'checkout','--quiet','--detach',head);git(repo,'update-ref','refs/heads/'+BRANCH,head)
    marker={**m,'fork_parent':base,'fork_commit':head}
    binding=cb.verify_fork(marker,batch,files,idx['checker_base'],repo,live=False)
    out.mkdir(exist_ok=True,parents=True)
    bundle=out/'part-002.bundle'
    if bundle.exists():bundle.unlink()
    git(repo,'-c','pack.threads=1','bundle','create',str(bundle.resolve()),'refs/heads/'+BRANCH,'^'+base)
    git(repo,'bundle','verify',str(bundle.resolve()))
    need(git(repo,'bundle','list-heads',str(bundle.resolve())).decode().strip()==head+' refs/heads/'+BRANCH,'wrong bundle ref')
    headers=bundle.read_bytes().split(b'\n\n',1)[0].splitlines()
    prereqs=[r[1:].split(b' ',1)[0].decode() for r in headers if r.startswith(b'-')]
    need(prereqs==[base],'bundle has unexpected prerequisite commits')
    return marker,binding,tree,bundle

def body(batch,idx,marker):
    pre=('Agent: Codex\nModel: GPT-6\n\nThis batch follows the four-way reduction of the pentagon-light case of the weighted 13-vertex Vega graph in Erdős 128. '
         'It adds one reduction for each of the four hypotheses and three child proofs for each reduction. '
         'The original upstream checker accepted all sixteen sources listed below.\n\n'
         f'The prerequisite was recorded in [signed receipt 38154](https://lefttosolve.com/r/38154). '
         f'The clean commit adds the listed files to upstream `{marker["fork_parent"]}`.\n\n'
         '| File | Verified SHA-256 |\n|---|---|\n')
    return pre+''.join(f'| `{p}` | `{idx["source_files"][p]["source_sha256"]}` |\n' for p in batch['paths'])

def work_commit(files,title,allowed):
    need(all((p in allowed) if isinstance(allowed,set) else p.startswith(allowed) for p in files),'work output scope')
    entries=[]
    for p,raw in files.items():
        oid=cb.git_blob(raw)
        r=api(WORK,'git/blobs',body={'encoding':'base64','content':base64.b64encode(raw).decode()})
        need(r['sha']==oid,'blob creation mismatch')
        entries.append({'path':p,'type':'blob','mode':'100644','sha':oid})
    for _ in range(6):
        old=resolve(WORK,WBRANCH)
        core=api(WORK,'git/commits/'+old)
        root=api(WORK,'git/trees/'+old+'?recursive=1')
        need(not root['truncated'],'incomplete work-branch tree')
        found={v['path']:v['sha'] for v in root['tree'] if v['path'] in files}
        if MARK in found and isinstance(allowed,set):
            need(found[MARK]==cb.git_blob(files[MARK]),'conflicting canonical clean-checker marker')
            return old,False
        need(all(found[p]==cb.git_blob(files[p]) for p in found),'conflicting existing work record')
        if len(found)==len(files):return old,False
        tree=api(WORK,'git/trees',body={'base_tree':core['tree']['sha'],'tree':entries})['sha']
        new=api(WORK,'git/commits',body={'message':title,'parents':[old],'tree':tree})['sha']
        try:
            updated=api(WORK,'git/refs/heads/'+WBRANCH,body={'sha':new,'force':False},method='PATCH')
            need(updated['object']['sha']==new,'branch update mismatch')
            return new,True
        except HTTPError as e:
            if e.code not in (409,422):raise
    raise RuntimeError('concurrent updates prevented a fast-forward work checkpoint')

def equivalent_fork(head, base, tree, read=api):
    need(cb.SHA.fullmatch(head) and cb.SHA.fullmatch(base) and cb.SHA.fullmatch(tree),'invalid fork identity')
    obj=read(FK,'git/commits/'+head)
    need(obj['sha']==head and [p['sha'] for p in obj['parents']]==[base] and obj['tree']['sha']==tree,
         'published fork differs from the registered single-parent source tree')
    return head

def poll(phase,minutes,package=None):
    deadline=time.monotonic()+minutes*60
    while True:
        try:
            if phase=='root':
                data=canonical();ready=data['root_blob']==BLOB
                if not ready and data['receipt']['state'] in ('rejected','failed'):
                    raise ValueError('terminal signed receipt without canonical prerequisite: '+str(data))
            else:
                manifest=load_manifest(package)
                fork=resolve(FK,BRANCH,missing=True)
                if fork:equivalent_fork(fork,manifest['base'],manifest['tree'])
                data={'phase':'fork','fork':fork,'wanted':manifest['head']};ready=bool(fork)
            data.update(checked_at=timestamp(),state='ready' if ready else 'waiting',phase=phase)
            cb.dump('watch.json',data);print(json.dumps(data),flush=True)
            if ready or time.monotonic()>=deadline:
                cb.output('state',data['state']);return
        except (OSError,subprocess.CalledProcessError) as e:
            cb.dump('watch.json',{'state':'retry','phase':phase,'error':str(e),'checked_at':timestamp()})
            if time.monotonic()>=deadline:raise
        time.sleep(max(1,min(150,deadline-time.monotonic())))

def load_manifest(locator):
    ref,base=locator.split(':')
    need(cb.SHA.fullmatch(ref) and cb.SHA.fullmatch(base),'unrecognized packet locator')
    data=json.loads(raw_content(content(WORK,ref,DEST+base+'/manifest.json')))
    need(data['base']==base and data['registration']==REG and data['plan']==cb.PLAN and data['branch']==BRANCH and
         data['root_blob']==BLOB and data['registration_index_sha256']==IDX and data['source_packet_sha256']==PKT,'invalid handoff manifest')
    return data

def preflight(args):
    m,batch,files,idx,sources=registration(args.plan,args.registration)
    signed=canonical();need(signed['root_blob']==BLOB,'part-001 is still outside canonical main')
    early=site_priority(batch['paths'])
    inventory,ledger=census(batch['paths'])
    signed=canonical();base=signed['main'];need(signed['root_blob']==BLOB,'canonical prerequisite lost')
    before=resolve(FK,BRANCH,missing=True)
    if before:
        existing_commit=api(FK,'git/commits/'+before)
        need(len(existing_commit['parents'])==1,'existing fork part is not single-parent')
        base=existing_commit['parents'][0]['sha']
    with tempfile.TemporaryDirectory() as tmp:
        repo=Path(tmp)/'upstream';out=Path(tmp)/'ready';new_repo(repo);fetch(repo,base);fetch(repo,idx['checker_base'])
        if before:cb.compare_upstream(base,repo)
        marker,binding,tree,bundle=make_bundle(repo,base,out,m,batch,files,idx,sources)
        if before:equivalent_fork(before,base,tree)
        pri=site_priority(batch['paths'])
        # A later upstream commit is compatible only when it retains this exact prerequisite and has no competing target.
        current=resolve(UP,'main')
        if current!=base:
            fetch(repo,current);need(exact_tree(repo,current,batch['paths']),'upstream prerequisite moved')
            cb.stock.stock_binding(repo,idx['checker_base'],current,current)
            for p,wanted in binding['prerequisites'].items():
                need(cb.digest(cb.git_object(repo,current,p))==wanted,'upstream prerequisite changed: '+p)
        existing=content(WORK,resolve(WORK,WBRANCH),DEST+base+'/manifest.json',missing=True)
        title='[batch] Four pentagon-light reductions and twelve child proofs for Erdős 128'
        props={'status':'READY_FOR_FORK_PUSH','observed':timestamp(),'receipt':signed['receipt'],'root':ROOT,'root_blob':BLOB,
               'registration':REG,'registration_index_sha256':IDX,'source_packet_sha256':PKT,'plan':cb.PLAN,'base':base,'tree':tree,
               'head':marker['fork_commit'],'fork':FK,'branch':BRANCH,'count':len(sources),'source_files':idx['source_files'],
               'bundle_bytes':bundle.stat().st_size,'bundle_sha256':cb.digest(bundle.read_bytes()),'bundle_git_blob':cb.git_blob(bundle.read_bytes()),
               'verified_current_main':current,'fresh_site_priority':pri,'github_open_pr_priority':inventory,'original_artifacts':idx['original_artifacts'],
               'stock_checker':binding['stock_checker'],'required_ancestor_sources':binding['prerequisites'],'fork_at_preflight':before,'clean_check_request_template':marker}
        if existing:
            prior=json.loads(raw_content(existing));need(all(prior[k]==props[k] for k in ('head','tree','base','bundle_sha256','source_files')),'existing handoff mismatch')
            revision=resolve(WORK,WBRANCH)
        else:
            import lzma
            outputs={'manifest.json':(json.dumps(props,indent=2,sort_keys=True)+'\n').encode(),'part-002.bundle':bundle.read_bytes(),
                     'PR-title.txt':(title+'\n').encode(),'PR-body.md':body(batch,idx,marker).encode(),'open-pr-ledger.json.xz':lzma.compress(ledger),
                     'stock-and-source-binding.json':(json.dumps(binding,indent=2,sort_keys=True)+'\n').encode(),
                     'earlier-site-snapshot.json':(json.dumps(early,indent=2)+'\n').encode(),
                     **{'sources/'+p:b for p,b in sources.items()}}
            prefix=DEST+base+'/'
            revision,_=work_commit({prefix+p:b for p,b in outputs.items()},'Prepare the clean W113 part-002 Git bundle against its canonical prerequisite',prefix)
        locator=revision+':'+base;readback=load_manifest(locator)
        need(readback['head']==marker['fork_commit'] and readback['bundle_git_blob']==cb.git_blob(bundle.read_bytes()),'durable manifest did not match')
        cb.dump('watch.json',{'state':'registered','locator':locator,'marker':marker,'manifest':DEST+base+'/manifest.json'})
        cb.output('locator',locator)

def authorize(locator):
    manifest=load_manifest(locator);marker=manifest['clean_check_request_template']
    published=resolve(FK,BRANCH,missing=True)
    need(published is not None and marker['fork_commit']==manifest['head'],'incomplete registered fork identity')
    equivalent_fork(published,manifest['base'],manifest['tree'])
    marker={**marker,'fork_commit':published}
    signed=canonical();need(signed['root_blob']==BLOB,'original canonical prerequisite missing')

    targets=list(manifest['source_files'])
    delta,_=census(targets,since=manifest['github_open_pr_priority']['started'])
    pri=site_priority(targets)
    with tempfile.TemporaryDirectory() as tmp:
        repo=Path(tmp)/'upstream';new_repo(repo);fetch(repo,signed['main'])
        need(exact_tree(repo,signed['main'],targets),'missing current canonical prerequisite')
        for p,wanted in manifest['required_ancestor_sources'].items():
            need(cb.digest(cb.git_object(repo,signed['main'],p))==wanted,'current ancestor differs: '+p)
        need(cb.stock.checker_state(repo,signed['main'])['target']==manifest['stock_checker']['historical']['target'],'registered Erdős declaration changed')
    # The verifier binds current ancestry and bytes again on the actual fork. No other repository is written.
    path=MARK
    owner=DEST+manifest['base']+'/clean-request-owner.json'
    me=int(os.environ['GITHUB_RUN_ID'])
    at=resolve(WORK,WBRANCH);old=content(WORK,at,path,missing=True)
    if old is not None:
        need(json.loads(raw_content(old))==marker,'part002 checker marker already differs')
        prior=content(WORK,at,owner,missing=True)
        resume=bool(prior and json.loads(raw_content(prior)).get('observer_run')==me)
        cb.dump('watch.json',{'state':'resume_existing' if resume else 'already_requested','fork':published,'marker':path})
        cb.output('control_ref',at);cb.output('start',str(resume).lower());return
    raw=(json.dumps(marker,sort_keys=True,indent=2)+'\n').encode()
    owner_data=(json.dumps({'observer_run':me,'fork_commit':published},sort_keys=True)+'\n').encode()
    head,created=work_commit({path:raw,owner:owner_data},'Request the original clean checker for the observed part-002 fork commit',{path,owner})
    cb.dump('watch.json',{'state':'requested' if created else 'already_requested','fork':published,'marker':path,'commit':head,'site_priority':pri,'open_pr_update':delta,'current_main':signed['main']})
    cb.output('control_ref',head);cb.output('start',str(created).lower())

def main():
    ap=argparse.ArgumentParser(description=__doc__);s=ap.add_subparsers(dest='op',required=True)
    p=s.add_parser('poll');p.add_argument('phase',choices=['root','fork']);p.add_argument('--minutes',type=int,default=120);p.add_argument('--package')
    p=s.add_parser('prepare');p.add_argument('--plan',required=True,type=Path);p.add_argument('--registration',required=True,type=Path)
    p=s.add_parser('authorize');p.add_argument('--package',required=True)
    a=ap.parse_args()
    if a.op=='poll':poll(a.phase,a.minutes,a.package)
    elif a.op=='prepare':preflight(a)
    else:authorize(a.package)
if __name__=='__main__':
    try:main()
    except Exception as e:
        cb.dump('watch.json',{'state':'blocked','reason':str(e),'checked_at':timestamp()})
        raise
