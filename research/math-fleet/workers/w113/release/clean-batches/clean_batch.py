"""Verify published W113 fork batches against the original proof source and verdict registry."""
import argparse
from datetime import datetime, timedelta, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import urllib.parse
import urllib.request
import zipfile

import stock_checker as stock

WORKER = 'research/math-fleet/workers/w113'
REQUESTS = WORKER + '/release/clean-batches/requests/'
PLAN = '509ee75afc661d35683ea84609a34730c63906fc'
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
UPSTREAM = 'lefttosolve2/open-math-agents'
FORK = 'tharunekam/open-math-agents'
PATH = re.compile(r'(proofs|reductions)/Erdos128\.erdos_128(?:\.[RH][1-9][0-9]*)+\.lean')
PART = re.compile(r'part-[0-9]{3}')
SHA = re.compile(r'[0-9a-f]{40}')
SHA256 = re.compile(r'[0-9a-f]{64}')


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def dump(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def output(key, value):
    if not isinstance(value, str):
        value = json.dumps(value, separators=(',', ':'))
    need('\n' not in value, 'multiline Actions output')
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        f.write(key + '=' + value + '\n')


def marker(path, allow_first=False):
    m = json.loads(Path(path).read_bytes())
    fields = {'schema','part','fork','branch','fork_commit','fork_parent','plan_commit',
              'registration_commit','registration_index','index_sha256','packet_sha256'}
    need(set(m) == fields and m['schema'] == 1, 'unrecognized batch request fields or schema')
    need(PART.fullmatch(m['part']) and (allow_first or int(m['part'][-3:]) >= 2), 'reserved or invalid part')
    need(Path(path).name == m['part'] + '.json', 'request filename and part differ')
    need(m['fork'] == FORK and m['plan_commit'] == PLAN, 'unexpected fork or plan')
    need(all(SHA.fullmatch(m[k]) for k in ('fork_commit','fork_parent','registration_commit')), 'invalid Git commit')
    need(m['fork_commit'] != m['fork_parent'], 'fork head equals its parent')
    need(all(SHA256.fullmatch(m[k]) for k in ('index_sha256','packet_sha256')), 'invalid registration digest')
    need(m['registration_index'].startswith(WORKER + '/release/') and re.fullmatch(
        r'(?:[A-Za-z0-9_-]+/)+[A-Za-z0-9_-]+\.json', m['registration_index']), 'unsafe registration path')
    need(re.fullmatch(r'batch/erdos128-vega13-light-' + m['part'] + r'-[0-9a-f]{12}', m['branch']), 'invalid fork branch')
    return m


def discover(args):
    before, head = args.before, args.head
    need(SHA.fullmatch(before) and SHA.fullmatch(head) and int(before,16), 'missing push comparison')
    raw = git(args.control, 'diff','--no-renames','--name-status','-z',before,head,'--',REQUESTS)
    tokens = raw.split(b'\0')[:-1]
    need(len(tokens) % 2 == 0, 'bad Git diff')
    requests=[]
    for status, name in zip(tokens[::2], tokens[1::2]):
        name = name.decode()
        need(status == b'A' and re.fullmatch(re.escape(REQUESTS) + r'part-[0-9]{3}\.json',name),
             'requests are immutable, append-only files')
        m = marker(Path(args.control)/name)
        requests.append({'part':m['part'],'request':name})
    need(0 < len(requests) <= 256, 'no new valid batch marker')
    output('matrix', {'include': requests})


def read_plan(plan_dir, m):
    d = Path(plan_dir) / WORKER / 'release/final/full-plan'
    need(git(plan_dir,'rev-parse','HEAD').decode().strip() == PLAN, 'incorrect plan checkout')
    for name in ('files.json','batches.json'):
        need((d/name).read_bytes()==git_object(plan_dir,PLAN,WORKER+'/release/final/full-plan/'+name),'plan working copy mismatch: '+name)
    files = json.loads((d/'files.json').read_bytes())
    batches = json.loads((d/'batches.json').read_bytes())
    matches=[b for b in batches if b['id']==m['part']]
    need(len(matches)==1 and matches[0]['branch']==m['branch'], 'unknown registered part or branch')
    batch=matches[0]
    paths=batch['paths']
    need(1<=len(paths)<=200 and len(set(paths))==len(paths), 'invalid registered batch size')
    need(all(PATH.fullmatch(p) and SHA256.fullmatch(files[p]) for p in paths), 'invalid registered source')
    return batch,files


def reductions(path):
    parts=Path(path).stem.split('.')
    return ['reductions/' + '.'.join(parts[:i+1]) + '.lean' for i in range(2,len(parts))
            if parts[i].startswith('R')]


def registration(m, batch, files, index_path):
    raw=Path(index_path).read_bytes()
    need(digest(raw)==m['index_sha256'], 'original index digest mismatch')
    idx=json.loads(raw)
    need(idx['registered_plan_commit']==PLAN and idx['batch']==batch, 'index differs from the registered plan')
    need(SHA.fullmatch(idx['formal_conjectures']) and SHA.fullmatch(idx['checker_base']), 'unpinned original checker')
    source=idx['source_files']; archives=idx['original_artifacts']; package=idx['packet']
    need(set(source)==set(batch['paths']), 'index claims different targets')
    need(package['sha256']==m['packet_sha256'] and package['archive']==m['part']+'.tar.xz', 'different original packet')
    packet=Path(index_path).with_name(package['archive']); packed=packet.read_bytes()
    need(len(packed)==package['bytes'] and digest(packed)==package['sha256'] and git_blob(packed)==package['git_blob'], 'original packet bytes mismatch')
    allowed={'index.json', *['sources/'+p for p in source], *[a['path'] for a in archives.values()]}
    used={str(r['artifact_id']) for r in source.values()}
    need(used==set(archives),'missing or unreferenced original verdict archive')
    originals={};seen=set()
    for aid,r in archives.items():
        need(re.fullmatch(r'[1-9][0-9]*',aid) and r['path']=='original-zips/'+aid+'.zip', 'unsafe original archive name')
    with tarfile.open(fileobj=io.BytesIO(packed),mode='r|xz') as tar:
        for member in tar:
            name=member.name
            need(name in allowed and name not in seen and member.isfile(),'unexpected, duplicate or nonregular packet member')
            seen.add(name)
            if name=='index.json':
                need(json.load(tar.extractfile(member))=={k:v for k,v in idx.items() if k!='packet'},'internal original index differs')
            elif name.startswith('sources/'):
                p=name.removeprefix('sources/');r=source[p]
                need(member.size==r['source_bytes'] and 0<member.size<=512*1024,'invalid source length: '+p)
                data=tar.extractfile(member).read()
                need(files[p]==digest(data)==r['source_sha256'] and git_blob(data)==r['source_git_blob'],'source/packet mismatch: '+p)
            else:
                aid=Path(name).stem
                need(member.size==archives[aid]['bytes'],'original ZIP length mismatch')
                data=tar.extractfile(member).read()
                need(digest(data)==archives[aid]['sha256'],'original ZIP digest mismatch')
                originals[aid]=data
    need(seen==allowed and len(seen)==package['member_count'],'missing registered packet members')
    for p in batch['paths']:
        r=source[p]
        typ='proof' if p.startswith('proofs/') else 'reduction'
        need(r['checker_exit']==0 and r['static_lint'] is True and r['verdict']=='accepted' and r['type']==typ, 'original check did not accept '+p)
        with zipfile.ZipFile(io.BytesIO(originals[str(r['artifact_id'])])) as z:
            name=r['receipt_member']
            need(z.namelist().count(name)==1, 'missing or duplicate original verdict')
            verdict=json.loads(z.read(name))
            native_type='step' if typ=='proof' else 'reduction'
            need(verdict['file']==p and verdict['verdict']=='accepted' and verdict['type']==native_type, 'wrong original verdict: '+p)
            prefix=name.removesuffix('verdict.json')
            need(int(z.read(prefix+'exit-code.txt').strip())==0, 'wrong genuine original checker exit')
            lint=json.loads(z.read(prefix+'lint.json'))
            need(lint.get('ok') is True and lint['file']==p, 'wrong genuine static lint')
            cmd=z.read(prefix+'command.txt').decode().split()
            need(len(cmd)==4 and cmd[:3]==['bash','tools/check.sh',p], 'wrong original checker command')
            if prefix+'source.sha256' in z.namelist():
                stamped=z.read(prefix+'source.sha256').decode().split()
                need(stamped==[files[p],p], 'original ZIP has another source digest')
            elif 'manifest.json' in z.namelist():
                need(json.loads(z.read('manifest.json'))[p]==files[p], 'original manifest has another source digest')
            else:
                versions=z.read(prefix+'versions.txt').decode().splitlines()
                need(any(line.split()==[files[p],p] for line in versions), 'original source hash absent from its receipt')
    return idx


def compare_upstream(parent, checker):
    remote='https://github.com/'+UPSTREAM+'.git'
    ref='refs/heads/main'
    listing=git(checker,'ls-remote',remote,ref).decode().split()
    need(len(listing)==2 and SHA.fullmatch(listing[0]) and listing[1]==ref,'cannot resolve upstream main')
    pinned=listing[0]
    evidence={'upstream':UPSTREAM,'ref':ref,'commit':pinned,'ancestor':parent}
    if pinned==parent:
        return {**evidence,'method':'exact upstream head'}
    # The commits endpoint is scoped to history reachable from this pinned main.
    # The date window efficiently selects a commit on very high-volume upstreams.
    stamp=datetime.fromtimestamp(int(git(checker,'show','-s','--format=%ct',parent)),timezone.utc)
    params={'sha':pinned,'per_page':100,'since':(stamp-timedelta(seconds=2)).isoformat(),
            'until':(stamp+timedelta(seconds=2)).isoformat()}
    headers={'User-Agent':'w113-clean-batch-verifier','Accept':'application/vnd.github+json'}
    if os.environ.get('GH_TOKEN'):
        headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
    for page in range(1,11):
        url='https://api.github.com/repos/'+UPSTREAM+'/commits?'+urllib.parse.urlencode({**params,'page':page})
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=25) as response:
                commits=json.load(response)
        except (OSError,ValueError):
            break
        if any(c['sha']==parent for c in commits):
            return {**evidence,'method':'GitHub reachable commit list','evidence_url':url}
        if len(commits)<100:
            break
    with tempfile.TemporaryDirectory(prefix='w113-upstream-ancestry-') as tmp:
        subprocess.run(['git','init','--quiet','--bare',tmp],check=True)
        for depth in (32,256,2048,None):
            depth_args=['--depth='+str(depth)] if depth else ['--unshallow']
            git(tmp,'fetch','--quiet','--no-tags','--filter=tree:0',*depth_args,remote,pinned+':'+ref)
            main=git(tmp,'rev-parse',ref).decode().strip()
            contains=subprocess.run(['git','-C',tmp,'merge-base','--is-ancestor',parent,main],
                                    stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'})
            if contains.returncode==0:
                return {**evidence,'method':'Git commit ancestry'}
            if git(tmp,'rev-parse','--is-shallow-repository').strip()==b'false':
                break
    raise ValueError('published parent has not landed in upstream main')


def git_object(repo, ref, p):
    return git(repo,'show',ref+':'+p)


def check_upstream_files(repo, upstream, expected):
    known=subprocess.run(['git','-C',str(repo),'cat-file','-e',upstream+'^{tree}'],
                         env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stderr=subprocess.DEVNULL)
    if known.returncode:
        git(repo,'fetch','--quiet','--no-tags','--filter=blob:none','--depth=1','https://github.com/'+UPSTREAM+'.git',upstream)
    for p,oid in expected.items():
        tree_entry=git(repo,'ls-tree',upstream,'--',p).decode().strip()
        need(tree_entry=='100644 blob '+oid+'\t'+p,'prerequisite absent or changed on upstream: '+p)


def verify_fork(m, batch, files, checker_base, repo, live=False):
    c=m['fork_commit']; parent=m['fork_parent']
    need(git(repo,'rev-parse','HEAD').decode().strip()==c,'fork checkout at wrong commit')
    header=git(repo,'cat-file','-p',c).split(b'\n\n',1)[0].splitlines()
    parents=[line[7:].decode() for line in header if line.startswith(b'parent ')]
    need(parents==[parent],'published commit must have precisely the registered parent')
    raw=git(repo,'diff','--no-renames','--name-status','-z',parent,c)
    records=raw.split(b'\0')[:-1]
    need(len(records)==2*len(batch['paths']) and set(records[::2])=={b'A'} and
         {p.decode() for p in records[1::2]}==set(batch['paths']),'published delta differs from registered part')
    need(not git(repo,'status','--porcelain=v1','--untracked-files=all'),'dirty fork checkout')
    target_sha={}
    for p in batch['paths']:
        data=git_object(repo,c,p)
        need(digest(data)==files[p] and git(repo,'ls-tree',c,'--',p).startswith(b'100644 blob '),'published source differs: '+p)
        need((Path(repo)/p).read_bytes()==data,'dirty or missing working copy: '+p)
        target_sha[p]={'sha256':files[p],'git_blob':git_blob(data),'bytes':len(data)}
    prerequisites=sorted((set(batch['requires_paths'])|{q for p in batch['paths'] for q in reductions(p)})-set(batch['paths']))
    parent_blobs={}
    parent_objects={}
    for p in prerequisites:
        need(PATH.fullmatch(p),'invalid registered prerequisite')
        src=git_object(repo,parent,p); key=digest(src)
        expected=files.get(p)
        if expected is None:
            expected=digest(git_object(repo,checker_base,p))
        need(key==expected,'prerequisite has not landed with registered bytes: '+p)
        parent_blobs[p]=key
        parent_objects[p]=git_blob(src)
    provenance=stock.stock_binding(repo,checker_base,parent,c)
    active=provenance['active']
    for p,h in active['file_sha256'].items():
        need(digest((Path(repo)/p).read_bytes())==h,'modified stock checker working copy: '+p)
    public={}
    if live:
        refs=git(repo,'ls-remote','https://github.com/'+FORK+'.git','refs/heads/'+m['branch']).decode().split()
        need(refs==[c,'refs/heads/'+m['branch']],'published fork branch does not resolve to the registered SHA')
        public=compare_upstream(parent,repo)
        check_upstream_files(repo,public['commit'],parent_objects)
        public['current_prerequisites']=parent_objects
    return {'part':m['part'],'fork':FORK,'branch':m['branch'],'fork_commit':c,'fork_parent':parent,
            'checker_base':checker_base,'tools_tree':active['tools_tree'],'tools':active['file_sha256'],'stock_checker':provenance,'published_sources':target_sha,'prerequisites':parent_blobs,
            'upstream':public,'paths':batch['paths'],'original_index_sha256':m['index_sha256'],
            'original_packet_sha256':m['packet_sha256'],'registration_commit':m['registration_commit'],'plan_commit':PLAN}


def plan(args):
    m=marker(args.request)
    batch,files=read_plan(args.plan,m)
    need(git(args.registration,'rev-parse','HEAD').decode().strip()==m['registration_commit'],'incorrect original registration')
    index=Path(args.registration)/m['registration_index']
    index_blob=git(args.registration,'rev-parse','HEAD:'+m['registration_index']).decode().strip()
    need(git_blob(index.read_bytes())==index_blob,'index differs from original Git object')
    idx=registration(m, batch, files, index)
    archive_path=str(Path(m['registration_index']).with_name(idx['packet']['archive']))
    need(git(args.registration,'rev-parse','HEAD:'+archive_path).decode().strip()==idx['packet']['git_blob'],'packet differs from original Git object')
    receipt=verify_fork(m,batch,files,idx['checker_base'],args.checker,live=True)
    receipt['formal_provenance']=stock.bind_formal(receipt['stock_checker'],args.formal)
    need(receipt['formal_provenance']['historical']['commit']==idx['formal_conjectures'],
         'historical catalog and original registered FC pin disagree')
    output('toolchain',receipt['formal_provenance']['active']['toolchain'])
    receipt['original_artifacts']=idx['original_artifacts']
    receipt['original_verdicts']={p:{k:v for k,v in r.items() if k in ('artifact_id','receipt_member','source_sha256','type')} for p,r in idx['source_files'].items()}
    lanes=[{'lane':i//4,'paths':batch['paths'][i:i+4]} for i in range(0,len(batch['paths']),4)]
    receipt['lanes']=lanes
    dump(args.out,receipt)
    output('matrix',{'include':[{'lane':l['lane']} for l in lanes]})


def setup(args):
    m=marker(args.request)
    batch,_=read_plan(args.plan,m)
    for k in ('fork_commit','fork_parent','part','registration_commit','registration_index'):
        output(k,m[k])
    directory=Path(m['registration_index']).parent
    output('registration_packet',str(directory/(m['part']+'.tar.xz')))
    patterns={'/tools/','/data/'}
    for p in batch['paths']+batch['requires_paths']:
        patterns.add('/'+p)
        patterns.update('/'+q for q in reductions(p))
    with open(os.environ['GITHUB_OUTPUT'],'a') as f:
        f.write('sparse<<W113_SPARSE_END\n'+'\n'.join(sorted(patterns))+'\nW113_SPARSE_END\n')


def pinned_base(args):
    m=marker(args.request)
    path=Path(args.registration)/m['registration_index']
    data=path.read_bytes()
    need(digest(data)==m['index_sha256'],'unbound registration index')
    sha=json.loads(data)['checker_base']
    need(SHA.fullmatch(sha),'bad checker base')
    output('commit',sha)


def formal_pins(args):
    active=stock.checker_state(args.checker,args.parent)['formal']
    historical=stock.checker_state(args.checker,args.original)['formal']
    output('active',active)
    output('historical',historical)


def run_lane(args):
    receipt=Path(args.binding).read_bytes()
    need(digest(receipt)==args.binding_sha256,'modified published binding')
    b=json.loads(receipt)
    repo=Path(args.checker).resolve()
    formal=Path(args.formal).resolve()
    out=Path(args.out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    lane=b['lanes'][args.lane]
    need(lane['lane']==args.lane and 1<=len(lane['paths'])<=4,'unregistered lane')
    need(git(repo,'rev-parse','HEAD').decode().strip()==b['fork_commit'],'wrong published fork')
    need(not git(repo,'status','--porcelain=v1','--untracked-files=all'),'dirty checker')
    active=b['formal_provenance']['active']
    version=stock.check_environment(formal,active)
    probe=None
    if args.lane==0:
        if active['commit']==b['formal_provenance']['historical']['commit']:
            probe={'identical_formal_tree':active['tree']}
        else:
            probe=stock.declaration_probe(formal,b['stock_checker']['historical']['target'],out/'target-probe')
    need(git(repo,'rev-parse','HEAD:tools').decode().strip()==b['tools_tree'],'published parent tools tree differs')
    for p,h in b['tools'].items():
        need(digest((repo/p).read_bytes())==h,'unverified checker '+p)
    for p,h in b['prerequisites'].items():
        need(digest((repo/p).read_bytes())==h,'unverified fork prerequisite '+p)
    env=dict(os.environ,OMA_FC=str(formal))
    results={}
    for i,p in enumerate(lane['paths']):
        folder=out/f'file-{i:02}';folder.mkdir()
        source_sha=digest((repo/p).read_bytes())
        need(source_sha==b['published_sources'][p]['sha256'],'unverified published source '+p)
        lint=['python3','-I','tools/lint.py',p,'data/catalog.json']
        cmd=['bash','tools/check.sh',p,str(folder/'verdict.json')]
        with (folder/'lint.json').open('wb') as stdout,(folder/'lint.stderr').open('wb') as stderr:
            lint_rc=subprocess.run(lint,cwd=repo,env=env,stdout=stdout,stderr=stderr).returncode
        with (folder/'check.stdout').open('wb') as stdout,(folder/'check.stderr').open('wb') as stderr:
            check_rc=subprocess.run(cmd,cwd=repo,env=env,stdout=stdout,stderr=stderr).returncode
        try:
            lint_data=json.loads((folder/'lint.json').read_bytes())
            verdict=json.loads((folder/'verdict.json').read_bytes())
        except (ValueError, FileNotFoundError):
            lint_data,verdict={},{}
        typ='step' if p.startswith('proofs/') else 'reduction'
        ok=(lint_rc==check_rc==0 and lint_data.get('ok') is True and verdict.get('file')==p
            and verdict.get('verdict')=='accepted' and verdict.get('type')==typ)
        members={f.name:digest(f.read_bytes()) for f in folder.iterdir() if f.is_file()}
        results[p]={'source_sha256':source_sha,'prior':b['original_verdicts'][p],
                    'lint_command':lint,'command':cmd,'lint_exit':lint_rc,'checker_exit':check_rc,
                    'accepted':ok,'directory':folder.name,'raw_file_sha256':members}
        dump(out/'lane.json',{'lane':args.lane,'part':b['part'],'published_commit':b['fork_commit'],
             'binding_sha256':args.binding_sha256,'lean':version,'formal':active['commit'],'mathlib':active['mathlib'],'target_probe':probe,'results':results})
    need(all(r['accepted'] for r in results.values()),'original checker did not accept every target')


def merge(args):
    binding=Path(args.binding).read_bytes();b=json.loads(binding)
    need(digest(binding)==args.binding_sha256,'binding artifact mismatch')
    rows={};lanes=set()
    for p in Path(args.results).rglob('lane.json'):
        doc=json.loads(p.read_bytes());i=doc['lane']
        need(isinstance(i,int) and 0<=i<len(b['lanes']) and i not in lanes,'unknown or duplicate lane')
        lanes.add(i)
        need(doc['binding_sha256']==args.binding_sha256 and doc['published_commit']==b['fork_commit']
             and doc['part']==b['part'] and doc['formal']==b['formal_provenance']['active']['commit'] and doc['mathlib']==b['formal_provenance']['active']['mathlib'],'lane belongs to another checker')
        changed_formal=b['formal_provenance']['active']['commit']!=b['formal_provenance']['historical']['commit']
        if i==0 and not changed_formal:
            need(doc['target_probe']=={'identical_formal_tree':b['formal_provenance']['active']['tree']},
                 'missing exact formal tree registration')
        if i==0 and changed_formal:
            probe=doc['target_probe']; folder=p.parent/'target-probe'
            expected_source=stock.probe_source(b['stock_checker']['historical']['target']).encode()
            need(probe['source_sha256']==digest(expected_source) and (folder/'PublishedTarget.lean').read_bytes()==expected_source,
                 'missing or changed original target declaration probe')
            expected_outputs={'PublishedTarget.lean','step-0.stdout','step-0.stderr','step-1.stdout','step-1.stderr'}
            need(set(probe['outputs'])==expected_outputs and all(digest((folder/f).read_bytes())==h for f,h in probe['outputs'].items()),
                 'changed target probe evidence')
        need(set(doc['results'])==set(b['lanes'][i]['paths']),'incomplete lane')
        for target,r in doc['results'].items():
            need(target not in rows and r['accepted'] and r['lint_exit']==r['checker_exit']==0,'failed or duplicate official file')
            need(r['source_sha256']==b['published_sources'][target]['sha256'] and r['prior']==b['original_verdicts'][target],'source/registration hash mismatch')
            folder=p.parent/r['directory']
            need(folder.parent==p.parent and set(r['raw_file_sha256'])=={'lint.json','lint.stderr','verdict.json','check.stdout','check.stderr'},'missing raw evidence')
            for fn,h in r['raw_file_sha256'].items():
                need(digest((folder/fn).read_bytes())==h,'raw checker artifact mismatch')
            v=json.loads((folder/'verdict.json').read_bytes());l=json.loads((folder/'lint.json').read_bytes())
            need(v['file']==target and v['type']==('step' if r['prior']['type']=='proof' else 'reduction') and v['verdict']=='accepted' and l['ok'] is True,'genuine verdict does not accept')
            need(r['command'][:3]==['bash','tools/check.sh',target] and len(r['command'])==4,'unexpected checker command')
            rows[target]={'lane':i,**r}
    need(lanes==set(range(len(b['lanes']))) and set(rows)==set(b['paths']),'incomplete verified batch')
    dump(args.out,{'part':b['part'],'passed':True,'published_commit':b['fork_commit'],'published_parent':b['fork_parent'],
         'fork':b['fork'],'branch':b['branch'],'binding_sha256':args.binding_sha256,'original_index_sha256':b['original_index_sha256'],
         'tools_tree':b['tools_tree'],'stock_checker':b['stock_checker'],'formal_provenance':b['formal_provenance'],'checked_files':len(rows),'results':rows})


def cli():
    ap=argparse.ArgumentParser(description=__doc__);sub=ap.add_subparsers(dest='operation',required=True)
    commands={formal_pins:('checker','parent','original'),discover:('control','before','head'),setup:('request','plan'),pinned_base:('request','registration'),
              plan:('request','plan','registration','checker','formal','out'),run_lane:('binding','binding_sha256','checker','formal','lane','out'),
              merge:('binding','binding_sha256','results','out')}
    for fn,keys in commands.items():
        item=sub.add_parser(fn.__name__)
        for k in keys:item.add_argument('--'+k.replace('_','-'),required=True,type=int if k=='lane' else str)
        item.set_defaults(call=fn)
    a=ap.parse_args()
    a.call(a)


if __name__=='__main__':
    cli()

