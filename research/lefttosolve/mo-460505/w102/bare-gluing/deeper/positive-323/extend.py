"""Extend the validated sample-323 first host by depth-first complete canonical orbit sweeps."""
import argparse
from collections import Counter, deque
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

WORKER = 'research/lefttosolve/mo-460505/w102'
SCOPE = WORKER + '/bare-gluing/deeper/positive-323'
WORKFLOW = '.github/workflows/w102-progress-waves.yml'
RUNNER = '.github/workflows/w102-progress-runner.yml'
REF = 'refs/heads/research/math-fleet/w102'
SOURCE = 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
ROOTS = 'cba28e956b0f97cc405007d122c689c531f3bcf6'
ROOT_HASH = '87d6052d275c4931c945a3454078fcff279ca0fba7ac1601ede99051d9025bb2'
PREFIX = '07048e43ea1659e0269376db949de292e84f792921948100b4388777746eb960'
SAMPLE = '5baa2e88f124bcdf1e5cd20b28daebcd59ad9ce523357eac21743f5bdbc8e362'


def check(valid, why):
    if not valid:
        raise ValueError(why)


def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()


def ident(hosts):
    return sha256(canonical(hosts)).hexdigest()


def git(*args, env=None, data=None, check=True):
    return subprocess.run(['git',*args],env=env,input=data,stdout=subprocess.PIPE,check=check)


def rev(ref):
    return git('rev-parse','--verify',ref).stdout.decode().strip()


def fresh_tip():
    git('fetch','--quiet','--no-tags','--depth=1','origin',REF)
    tip=rev('FETCH_HEAD')
    for path in (SCOPE+'/extend.py',SCOPE+'/resume-census.py',WORKFLOW,RUNNER):
        check(rev(tip+':'+path)==rev(os.environ['GITHUB_SHA']+':'+path),'Search code changed: '+path)
    return tip


def publish(node_id, node, receipt, tmp):
    paths = {SCOPE+'/nodes/'+node_id+'.json':node,SCOPE+'/receipts/'+node_id+'.json':receipt}
    blobs = {path:git('hash-object','-w','--stdin',data=body).stdout.decode().strip()
             for path,body in paths.items()}
    env={**os.environ,'GIT_INDEX_FILE':str(tmp/'publish-index')}
    for n in range(8):
        tip=fresh_tip()
        git('read-tree',tip,env=env)
        existing=[]
        for path,blob in blobs.items():
            exists=bool(git('ls-tree',tip,'--',path).stdout)
            existing.append(exists)
            if exists:
                check(rev(tip+':'+path)==blob,'Conflicting existing result '+path)
            else:
                git('update-index','--add','--cacheinfo','100644,'+blob+','+path,env=env)
        if all(existing): return tip
        check(not any(existing),'Partial pre-existing publication')
        tree=git('write-tree',env=env).stdout.decode().strip()
        title='mo-460505: extend sample 323 positive first-host prefix '+node_id[:14]+' (0 new Lean placeholders)'
        commit=git('commit-tree',tree,'-p',tip,'-m',title).stdout.decode().strip()
        if git('push','--porcelain','origin',commit+':'+REF,check=False).returncode==0:
            return commit
        time.sleep(min(15,2**n))
    raise RuntimeError('Unable to publish against current W102 tip; rerun the lane')


def audit(result, hosts):
    rows=result['witnesses']
    outcomes=Counter(row[4]+':'+str(row[5]) for row in rows)
    require_unique = len({tuple(row[:4]) for row in rows}) == len(rows)
    check(result['sample_index']==323 and result['sample_sha256']==SAMPLE
          and result['input_hosts']==hosts and result['input_host_sha256']==ident(hosts),
          'Canonical result belongs to another prefix')
    check(result['survivor_limit']==0 and result['enumeration_exhausted'] is True
          and result['signed_placements']==result['signed_placements_checked']==len(rows)
          and require_unique and result['outcomes']==outcomes
          and len(result['survivors'])==outcomes.get('survived:0',0)
          and result['ambient_completion_proved'] is False, 'Incomplete canonical census')
    orbit=result['selected_orbit_zero_based']
    counts={int(i):n for i,n in result['unsigned_counts_by_unassigned_orbit'].items()}
    check(set(counts)==set(range(36))-{h['orbit'] for h in hosts}
          and orbit==min(counts,key=lambda i:(counts[i],i)) and 4*counts[orbit]==len(rows),
          'Orbit does not match the least available unsigned count')
    children=[x['host'] for x in result['survivors']]
    check(len({ident(h) for h in children})==len(children),'Duplicate child')
    for item in result['survivors']:
        replay=item['independent_local_replay']
        check(item['host']['orbit']==orbit and replay['vector_hosts']==len(hosts)+1
              and replay['every_triangle_class_passes_forced_join_test'] is True
              and replay['theorem_complete'] is False,'Independent replay missing')
    return children


def load_saved(tip,tmp):
    tree=tip+':'+SCOPE+'/nodes'
    if git('cat-file','-e',tree,check=False).returncode:
        return {}
    dest=tmp/'restored'
    dest.mkdir()
    archive=tmp/'nodes.tar'
    git('archive','--output='+str(archive),tree)
    subprocess.run(['tar','-xf',str(archive),'-C',str(dest)],check=True)
    return {p.stem:json.loads(p.read_bytes()) for p in dest.glob('*.json')}


def run():
    check(os.environ.get('GITHUB_REF')==REF and os.environ.get('GITHUB_REPOSITORY')=='tharunekam/math-work',
          'Ref or repository outside W102')
    check(not sys.flags.optimize and not os.environ.get('PYTHONOPTIMIZE'),'Canonical assertions disabled')
    check(rev('HEAD')==os.environ['GITHUB_SHA'],'Trigger checkout mismatch')
    with tempfile.TemporaryDirectory(prefix='w102-positive-323-') as td:
        tmp=Path(td)
        for sh in (SOURCE,ROOTS):
            git('fetch','--quiet','--depth=1','--no-tags','origin',sh)
            check(rev('FETCH_HEAD')==sh,'Immutable fetch mismatch')
        src=tmp/'src'; src.mkdir()
        archive=tmp/'src.tar'
        git('archive','--output='+str(archive),SOURCE+':'+WORKER+'/constructions')
        subprocess.run(['tar','-xf',str(archive),'-C',str(src)],check=True)
        previous=WORKER+'/bare-gluing/deeper/results/25dcce1340f4c68e/'
        raw=git('show',ROOTS+':'+previous+'extensions/positive-323-3.json').stdout
        check(sha256(raw).hexdigest()==ROOT_HASH,'Positive root receipt changed')
        root_result=json.loads(raw);hosts0=root_result['hosts']
        check(root_result['sample']==323 and root_result['one_based_case']==3 and len(hosts0)==1 and ident(hosts0)==PREFIX
              and root_result['global_status']==0 and root_result['global_stage']=='survived'
              and root_result['local_replay']['certified_27_point_plane_cosets']==810,'Invalid positive root')
        parent=json.loads(git('show',ROOTS+':'+previous+'host-323/cases-00001-00064.json').stdout)
        check(parent['rows'][2]['case']==3 and parent['rows'][2]['status']=='UNRESOLVED'
              and parent['rows'][2]['host']==hosts0[0],'Case does not match first-host census')
        saved_tip=fresh_tip()
        saved=load_saved(saved_tip,tmp)
        paused=False
        queue=deque([(3,hosts0)])
        visited=set()
        checker=tmp/'checks.so'
        subprocess.run(['g++','-O1','-std=c++17','-shared','-fPIC',str(src/'check-plane-classes.cpp'),'-o',str(checker)],check=True)
        binary_sha=sha256(checker.read_bytes()).hexdigest()
        expanded=0
        deadline=time.monotonic()+35*60
        while queue:
            coordination=WORKER+'/bare-gluing/deeper/coordination.json'
            current=fresh_tip()
            if git('ls-tree',current,'--',coordination).stdout:
                rule=json.loads(git('show',current+':'+coordination).stdout)
                check(rule.get('scope')=='W102 bare first-host continuation','Unknown coordination scope')
                if 323 in rule['pause_roots']:
                    paused=True
                    break
            root,hosts=queue.pop()
            key=ident(hosts)
            check(key not in visited,'Duplicate root path')
            visited.add(key)
            if key in saved:
                n=saved[key]
                check(n['node']==key and n['root_index']==root and n['roots_commit']==ROOTS
                      and n['depth']==len(hosts) and n['input_hosts']==hosts and n['enumeration_exhausted'] is True,
                      'Invalid persisted frontier entry')
                stored=git('show',saved_tip+':'+SCOPE+'/receipts/'+key+'.json').stdout
                check(sha256(stored).hexdigest()==n['receipt_sha256'],'Resumed evidence digest mismatch')
                children=audit(json.loads(stored),hosts)
                check(children==n['survivors'],'Resumed child list differs from evidence')
            else:
                if expanded>=12 or time.monotonic()>=deadline:
                    queue.append((root,hosts))
                    print('Budget reached. Rerunning this workflow resumes from immutable node records.',flush=True)
                    break
                hp=tmp/'hosts.json'; rp=tmp/'result.json'
                hp.write_bytes(canonical({'sample_index':323,'hosts':hosts}))
                print('Checking root',root,'depth',len(hosts),'prefix',key,flush=True)
                subprocess.run([sys.executable,str(src/'screen-one-bose-orbit.py'),'--sample','323',
                                '--hosts',str(hp),'--checker',str(checker),'--output',str(rp)],check=True,timeout=600)
                result=json.loads(rp.read_bytes()); children=audit(result,hosts)
                check(result['checker_sha256']==binary_sha,'Checker hash mismatch')
                evidence=canonical(result)+b'\n'
                n={'node':key,'root_index':root,'root_index_base':1,'depth':len(hosts),'input_hosts':hosts,
                   'source_commit':SOURCE,'roots_commit':ROOTS,'root_census_sha256':ROOT_HASH,
                   'trigger_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],
                   'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'sample':323,
                   'selected_orbit':result['selected_orbit_zero_based'],'signed_placements':len(result['witnesses']),
                   'outcomes':result['outcomes'],'survivors':children,'enumeration_exhausted':True,
                   'receipt_sha256':sha256(evidence).hexdigest(),'ambient_completion_proved':False,
                   'full_prefixes_awaiting_model_verification':[hosts+[h] for h in children if len(hosts)+1==36]}
                commit=publish(key,canonical(n)+b'\n',evidence,tmp)
                print('PUBLISHED',commit,'root',root,'depth',len(hosts),'checked',n['signed_placements'],
                      'survivors',len(children),'node',key,flush=True)
                expanded+=1
            if len(hosts)<35:
                queue.extend((root,hosts+[h]) for h in reversed(children))
        print('New censuses',expanded,'frontier exhausted',not queue,flush=True)
        with open(os.environ['GITHUB_OUTPUT'],'a') as stream:
            print('more='+str(bool(queue) and expanded>0 and not paused).lower(),file=stream)


if __name__=='__main__':
    run()
