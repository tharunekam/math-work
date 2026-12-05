"""Prepare or validate an exact, one-use continuation request after a productive fourth wave."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

REPO='tharunekam/math-work'
BRANCH='research/math-fleet/w102'
WORKER='research/lefttosolve/mo-460505/w102'
DEEP=WORKER+'/bare-gluing/deeper'
STORE=DEEP+'/results/25dcce1340f4c68e'
SCI=DEEP+'/positive-323'
CONTROL=WORKER+'/bare-gluing/continuation-control'
WORKFLOWS='.github/workflows/'
ORIGINAL=WORKFLOWS+'w102-progress-waves.yml'
NEXT=WORKFLOWS+'w102-resume-checkpoints.yml'
SOLO=WORKFLOWS+'w102-deeper-bare.yml'
SOURCE='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
FIRST='07048e43ea1659e0269376db949de292e84f792921948100b4388777746eb960'
ROOTS=(211,219,248,249,257,291,293,294,296,302,323)

def need(test,message):
    if not test:raise RuntimeError(message)

def cmd(*args):
    return subprocess.check_output(args)

def git(*args):
    return cmd('git',*args)

def api(path):
    return json.loads(cmd('gh','api',path))

def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()

def identify(hosts):
    return sha256(canonical(hosts)).hexdigest()

def ghpath(part):
    return 'repos/'+REPO+'/actions/'+part

def blob_at(commit,path):
    return json.loads(git('show',commit+':'+path))

def list_files(commit,*paths):
    raw=git('ls-tree','-r',commit,'--',*paths).decode()
    return {line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in raw.splitlines()}

def lane_paths(kind):
    if kind=='census':return (STORE,)
    return tuple(SCI+'/'+p for p in ('geometry','pruned','intervals','nodes','receipts'))

def run_owns(run,kind):
    path=run['path'].split('@')[0]
    if path==SOLO:return kind=='census'
    if path==ORIGINAL:return True
    if path==NEXT:return run['display_title'].startswith('[w102-checkpoint] '+kind+' ')
    return False

def compatible_runs(kind,current):
    # Filter by branch and active status, then paginate so queued jobs cannot be hidden by new runs.
    for status in ('queued','in_progress','waiting','pending','requested'):
        page=1
        while True:
            data=api(ghpath('runs')+f'?branch=research%2Fmath-fleet%2Fw102&status={status}&per_page=100&page={page}')['workflow_runs']
            for r in data:
                if current and r['id']>current and r['path'].split('@')[0]==NEXT:
                    continue  # Older intake is first in line; later intake sees this reservation.
                if r['id']!=current and run_owns(r,kind):
                    raise RuntimeError(f'Lane already reserved by active run {r["id"]}')
            if len(data)<100:break
            page+=1

def predecessor(kind,run,attempt):
    meta=api(ghpath(f'runs/{run}'))
    need(meta['head_branch']==BRANCH and meta['head_repository']['full_name']==REPO and
         meta['event']=='push' and meta['status']=='completed' and meta['run_attempt']==attempt and
         meta['path'].split('@')[0] in (ORIGINAL,NEXT) and run_owns(meta,kind),'Predecessor is not the completed current attempt of this lane')
    jobs=api(ghpath(f'runs/{run}/attempts/{attempt}/jobs')+'?per_page=100')['jobs']
    label=(kind+'_4' if meta['path'].split('@')[0]==ORIGINAL else 'wave_4')+' / work'
    chosen=[j for j in jobs if j['name']==label and j['conclusion']=='success']
    need(len(chosen)==1,'Fourth bounded wave did not complete successfully')
    # gh handles redirects to signed job-log storage. No log or token is printed.
    # The Actions log can contain ANSI sequences. Capture raw bytes privately; never print them.
    log=cmd('gh','api','--allow-escape-sequences',ghpath(f'jobs/{chosen[0]["id"]}/logs')).decode(errors='replace')
    pattern=r'PUBLISHED[^\r\n]{0,100}?\b([0-9a-f]{40})\b'
    commits=re.findall(pattern,log)
    need(commits,'Fourth wave did not publish a scientific receipt')
    if kind=='positive':
        need(re.search(r'New censuses \d+ frontier exhausted False',log),'Positive frontier reported completion')
    else:
        need(re.search(r'remaining active root IDs \[[^\]]+\] continue True',log),'Census is complete or failed to make durable progress')
    return meta['head_sha'],commits[-1],chosen[0]['id']

def canonical_driver(tmp):
    git('fetch','--quiet','--no-tags','--depth=1','origin',SOURCE)
    archive=tmp/'source.tar'
    git('archive','--output='+str(archive),SOURCE+':'+WORKER+'/constructions')
    src=tmp/'source';src.mkdir()
    subprocess.run(['tar','-xf',str(archive),'-C',str(src)],check=True)
    return runpy.run_path(str(src/'screen-one-bose-orbit.py'))

def pending(kind,tip,files,tmp):
    coord=DEEP+'/coordination.json'
    pauses=set()
    if git('ls-tree',tip,'--',coord):
        r=blob_at(tip,coord);need(r.get('scope')=='W102 bare first-host continuation','Invalid reservation scope')
        pauses.update(r['pause_roots'])
    driver=None
    def options(sample,hosts):
        nonlocal driver
        if driver is None:driver=canonical_driver(tmp)
        path=tmp/f'{sample}-base.json';path.write_bytes(canonical(driver['make_base'](sample)))
        g,opts=driver['options_after'](path,hosts)
        orbit=min(opts,key=lambda i:(len(opts[i]),i))
        return g,orbit,sorted(opts[orbit],key=lambda x:(x[3],x[4]))
    if kind=='census':
        for root in ROOTS:
            if root in pauses:continue
            bare=STORE+f'/bare-{root:03d}.json'
            if bare not in files:return {'operation':'bare_geometry','sample':root}
            if blob_at(tip,bare)['status']!='UNRESOLVED' or STORE+f'/host-{root:03d}-summary.json' in files:continue
            _,orbit,choices=options(root,[])
            total=4*len(choices)
            for start in range(0,total,64):
                end=min(start+64,total)
                if STORE+f'/host-{root:03d}/cases-{start+1:05d}-{end:05d}.json' not in files:
                    return {'operation':'first_host_interval','sample':root,'orbit':orbit,'first_case':start+1,'last_case':end,'signed_orbit_size':total}
            return {'operation':'finalize_first_orbit','sample':root,'orbit':orbit,'signed_orbit_size':total}
        return None
    if 323 in pauses:return None
    receipt=STORE+'/extensions/positive-323-3.json'
    first=blob_at(tip,receipt)['hosts'];need(identify(first)==FIRST,'Invalid source root')
    nodepath=lambda k:SCI+'/nodes/'+k+'.json'
    if nodepath(FIRST) in files:todo=[first]
    else:
        g,orbit,choices=options(323,first)
        need(orbit==13 and len(choices)==855,'Second-host catalogue changed')
        todo=[]
        for _,_,_,v,a in reversed(choices):
            for sa,sv in reversed(list(product((0,1),repeat=2))):
                todo.append(first+[{'orbit':13,'vertex_a':list(g['PG'][a]),'vertex_v':list(g['PG'][v]),'signs':[sa,sv]}])
    while todo:
        h=todo.pop();key=identify(h)
        base={'sample':323,'first_host_case':3,'prefix_sha256':key,'depth':len(h)}
        if len(h)>=2:
            path=SCI+'/pruned/'+key+'.json'
            if path not in files:path=SCI+'/geometry/'+key+'.json'
            if path not in files:return {**base,'operation':'conditional_geometry'}
            r=blob_at(tip,path);need(r['input_hosts']==h and r['prefix_sha256']==key,'Wrong restored prefix')
            if r['status'] in ('EXCLUDED','GLOBAL_NECESSITY_FAILED'):continue
            need(r['status']=='UNRESOLVED' and r['global_status']==0,'Invalid saved survivor')
        if nodepath(key) in files:
            n=blob_at(tip,nodepath(key))
            need(n['input_hosts']==h and n['enumeration_exhausted'] is True,'Incomplete saved node')
            if len(h)<35:todo.extend(h+[v] for v in reversed(n['survivors']))
            continue
        _,orbit,choices=options(323,h);total=4*len(choices)
        for start in (list(range(0,total,128)) or [0]):
            end=min(start+128,total)
            if SCI+f'/intervals/{key}/signed-{start:05d}-{end:05d}.json' not in files:
                return {**base,'operation':'next_orbit_interval','orbit':orbit,'signed_start_inclusive':start,'signed_end_exclusive':end,'signed_orbit_size':total}
        return {**base,'operation':'finalize_next_orbit','orbit':orbit,'signed_orbit_size':total}
    return None

def latest_productive(kind,run,current):
    # Repository-wide listing also works before the new W102-only workflow's first run.
    page=1
    while True:
        items=api(ghpath('runs')+f'?branch=research%2Fmath-fleet%2Fw102&event=push&per_page=100&page={page}')['workflow_runs']
        for r in items:
            workflow=r['path'].split('@')[0]
            if r['id']<=run or r['id']==current or r['status']!='completed' or workflow not in (ORIGINAL,NEXT) or not run_owns(r,kind):continue
            jobs=api(ghpath(f'runs/{r["id"]}/jobs')+'?per_page=100')['jobs']
            label=(kind+'_1' if workflow==ORIGINAL else 'wave_1')+' / work'
            if any(j['name']==label and j['conclusion'] not in ('skipped','cancelled') for j in jobs):
                raise RuntimeError(f'An intervening scientific run {r["id"]} owns the continuation')
        if len(items)<100 or min(r['id'] for r in items)<=run:break
        page+=1

def live_ref():
    git('fetch','--quiet','--depth=1','--no-tags','origin','refs/heads/'+BRANCH)
    return git('rev-parse','FETCH_HEAD').decode().strip()

def make_request(kind,run,attempt,tip,current=0):
    compatible_runs(kind,current)
    latest_productive(kind,run,current)
    head,scientific,job=predecessor(kind,run,attempt)
    need(re.fullmatch(r'[a-f0-9]{40}',tip),'Checkpoint must be an exact commit')
    comparison=api(f'repos/{REPO}/compare/{scientific}...{tip}?per_page=1')
    need(comparison['status'] in ('ahead','identical'),'The last scientific receipt is outside the requested checkpoint')
    git('fetch','--quiet','--depth=2','--no-tags','origin',scientific)
    science=lane_paths(kind)
    additions=git('diff-tree','--no-commit-id','--name-status','-r',scientific+'^',scientific,'--',*science).decode().splitlines()
    new=[line.split('\t')[1] for line in additions if line.startswith('A\t') and line.endswith('.json')]
    need(new,'The last published commit must add a genuine lane receipt')
    paths=list_files(tip,*science)
    auth={p:git('rev-parse',scientific+':'+p).decode().strip() for p in new}
    need(all(paths.get(p)==sha for p,sha in auth.items()),'Published fourth-wave evidence has changed')
    # The called worker can reach all remaining cases of the lane; any declared external
    # reservation inside it therefore conflicts. Expired reservations cannot block research.
    reservations=list_files(tip,CONTROL+'/reservations/'+kind)
    for path in reservations:
        lease=blob_at(tip,path)
        need(lease['lane']==kind and lease['status'] in ('ACTIVE','RELEASED'),'Malformed reservation')
        if lease['status']=='ACTIVE':
            expiry=datetime.fromisoformat(lease['expires_utc'].replace('Z','+00:00'))
            need(expiry.tzinfo is not None and expiry<=datetime.now(timezone.utc),'Unexpired external reservation '+path)
    controls={p:sha for p,sha in list_files(tip,DEEP+'/coordination.json').items()}
    digest=sha256(canonical({'scientific_blobs':paths,'scheduling_inputs':controls})).hexdigest()
    with tempfile.TemporaryDirectory(prefix='w102-request-') as t:
        next_unit=pending(kind,tip,paths,Path(t))
    need(next_unit is not None,'This lane has no unreserved work')
    return {'schema':1,'lane':kind,'predecessor_run_id':run,'predecessor_attempt':attempt,'predecessor_head_sha':head,
            'fourth_wave_job_id':job,'last_published_scientific_commit':scientific,'last_published_receipts':auth,
            'checkpoint_commit':tip,'checkpoint_science_sha256':digest,'next_unreserved_unit':next_unit,
            'reserved_range':'remaining canonical depth-first frontier' if kind=='positive' else 'remaining signed first-host intervals in canonical sample order'}

def manifest_path(request):
    return CONTROL+'/requests/'+request['lane']+f'/{request["predecessor_run_id"]}-{request["predecessor_attempt"]}-{request["checkpoint_commit"]}.json'

def scientific_digest(tip,kind):
    blobs=list_files(tip,*lane_paths(kind))
    controls=list_files(tip,DEEP+'/coordination.json')
    return sha256(canonical({'scientific_blobs':blobs,'scheduling_inputs':controls})).hexdigest()

def check_published(request,tip,except_path=None):
    folder=CONTROL+'/requests/'+request['lane']
    for p in list_files(tip,folder):
        if p==except_path:continue
        old=blob_at(tip,p)
        if old.get('checkpoint_science_sha256') is not None:
            fp=old['checkpoint_science_sha256']
        else:
            pin=old['checkpoint_commit']
            need(re.fullmatch(r'[a-f0-9]{40}',pin),'Invalid older checkpoint')
            git('fetch','--quiet','--depth=1','--no-tags','origin',pin)
            fp=scientific_digest(pin,request['lane'])
        if fp==request['checkpoint_science_sha256']:
            # One immutable failed-before-admission intake. This does not permit retrying
            # a scientific wave or any other duplicate fingerprint. The old workflow
            # cannot be admitted after this coordinator change, and active lane checks
            # still apply. Verify the exact old run, attempt and every job on each retry.
            old_path=CONTROL+'/requests/positive/47507563874-1-2411aa84fc195f4ea6afa596b250d3bd44b52a45.json'
            need(p==old_path and request['lane']=='positive' and request['predecessor_run_id']==47507563874
                 and request['predecessor_attempt']==1,'This scientific state was already requested')
            failed=api(ghpath('runs/47535312728'))
            need(failed['head_sha']=='e947cb18a7b29e0e42047cfe788b1af0ba149db4'
                 and failed['path'].split('@')[0]==NEXT and failed['head_branch']==BRANCH
                 and failed['run_attempt']==1 and failed['status']=='completed' and failed['conclusion']=='failure',
                 'Old intake is not the exact terminal failed admission')
            jobs=api(ghpath('runs/47535312728/attempts/1/jobs')+'?per_page=100')['jobs']
            need(len(jobs)==5 and {j['name'] for j in jobs}=={'admit','wave_1','wave_2','wave_3','wave_4'}
                 and all(j['status']=='completed' and j['conclusion']==('failure' if j['name']=='admit' else 'skipped') for j in jobs),
                 'Old request did not fail exclusively before scientific work')
            # The retry is itself an ordinary one-use manifest, so a further duplicate
            # is rejected by the unchanged path check when its fingerprint is seen.

def main():
    p=argparse.ArgumentParser(description=__doc__)
    action=p.add_subparsers(dest='mode',required=True)
    prep=action.add_parser('prepare')
    prep.add_argument('--lane',choices=('census','positive'),required=True)
    prep.add_argument('--predecessor-run',type=int,required=True)
    prep.add_argument('--attempt',type=int,required=True)
    action.add_parser('validate');args=p.parse_args()
    current=int(os.environ.get('GITHUB_RUN_ID',0)) if args.mode=='validate' else 0
    actual=live_ref()
    if args.mode=='prepare':
        tip=git('rev-parse','HEAD').decode().strip()
        need(tip==actual,'Fast-forward the checkout to the latest W102 commit first')
        built=make_request(args.lane,args.predecessor_run,args.attempt,tip)
        check_published(built,tip)
        dest=Path(manifest_path(built));dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open('x') as stream:stream.write(json.dumps(built,indent=2,sort_keys=True)+'\n')
        print(dest);print(f'[w102-checkpoint] {args.lane} {args.predecessor_run}/{args.attempt}')
        return
    need(os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF']=='refs/heads/'+BRANCH,'Unexpected CI checkout')
    event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
    trigger=os.environ['GITHUB_SHA'];tip=event['before']
    git('fetch','--quiet','--depth=2','--no-tags','origin',trigger)
    need(git('rev-parse',trigger+'^').decode().strip()==tip,'A request push must contain exactly one new commit')
    changes=git('diff-tree','--no-commit-id','--name-status','-r',tip,trigger).decode().splitlines()
    need(len(changes)==1 and changes[0].startswith('A\t'),'A request must add its single new manifest')
    path=changes[0].split('\t')[1]
    need(re.fullmatch(re.escape(CONTROL)+r'/requests/(positive|census)/[1-9][0-9]*-[1-9][0-9]*-[0-9a-f]{40}\.json',path),'Invalid request path')
    req=blob_at(trigger,path)
    need(req['checkpoint_commit']==tip and path==manifest_path(req),'The requested receipt does not identify its immutable parent')
    lane=req['lane'];run=req['predecessor_run_id'];attempt=req['predecessor_attempt']
    need(event['head_commit']['message'].splitlines()[0]==f'[w102-checkpoint] {lane} {run}/{attempt}','Unexpected intake subject')
    expected=make_request(lane,run,attempt,tip,current)
    compact={'schema','lane','predecessor_run_id','predecessor_attempt','last_published_scientific_commit','checkpoint_commit','next_unreserved_unit'}
    need(req==expected or (set(req)==compact and req=={k:expected[k] for k in compact}),
         'Manifest differs from the actual next unreserved scientific unit')
    check_published(expected,tip)
    # Local results or retirement notices posted after the request may have advanced the frontier.
    # Unrelated W102 work can land without invalidating this scientific digest.
    for scope in (*lane_paths(lane),DEEP+'/coordination.json',CONTROL+'/reservations/'+lane):
        need(list_files(tip,scope)==list_files(actual,scope),'Relevant scientific or reservation state moved before admission')
    need(list_files(trigger,CONTROL+'/resume.py',NEXT)==list_files(actual,CONTROL+'/resume.py',NEXT),'Coordinator changed before admission')
    with open(os.environ['GITHUB_OUTPUT'],'a') as out:print('kind='+lane,file=out)
    print('Admitted one exclusive lane continuation:',lane,req['next_unreserved_unit'],flush=True)

if __name__=='__main__':main()
