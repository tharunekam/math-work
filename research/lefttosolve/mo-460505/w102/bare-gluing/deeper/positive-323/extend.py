"""Extend the validated sample-323 first host by depth-first complete canonical orbit sweeps."""
import argparse
import importlib.util
from itertools import product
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
BOOTSTRAP = '0d23ce71ac66516f88fb09c1623ac69f83133682'
BOOT_HASH = '535460f9a2744e4faf080a8ad00ceab58715f57959dd18fa81282fecfacc9dd4'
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


def publish(node_id,node,receipt,tmp):
    paths={SCOPE+'/nodes/'+node_id+'.json':node,SCOPE+'/receipts/'+node_id+'.json':receipt}
    return publish_files(paths,'mo-460505: finish positive sample 323 prefix '+node_id[:14],tmp)


def publish_files(paths,title,tmp):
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


def node_chunks(src,checker,hosts,key,tmp,deadline):
    spec=importlib.util.spec_from_file_location('w102_canonical_orbit',src/'screen-one-bose-orbit.py')
    driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(driver)
    basefile=tmp/'enumerator-base.json';basefile.write_bytes(canonical(driver.make_base(323)))
    hostfile=tmp/'enumerator-hosts.json';hostfile.write_bytes(canonical({'sample_index':323,'hosts':hosts}))
    tools,options=driver.options_after(basefile,hosts)
    orbit=min(options,key=lambda i:(len(options[i]),i));choices=sorted(options[orbit],key=lambda x:(x[3],x[4]))
    full_counts={str(i):len(v) for i,v in options.items()}
    ranges=[(i,min(i+32,len(choices))) for i in range(0,len(choices),32)] or [(0,0)]
    outcomes=Counter();survivors=[];rows=[];pieces={};binary_ids={};more=0;result=None
    cohort=fresh_tip()
    for a,b in ranges:
        path=SCOPE+f'/intervals/{key}/signed-{4*a:05d}-{4*b:05d}.json'
        if git('ls-tree',cohort,'--',path).stdout:
            raw=git('show',cohort+':'+path).stdout
            chunk=json.loads(raw)
        else:
            if time.monotonic()>=deadline:return None,more
            driver.options_after=lambda _base,_fixed:(tools,{orbit:choices[a:b]})
            chunk=driver.screen(323,hostfile,0,checker)
            # Rehydrate tuples before checking or storing stable JSON.
            chunk=json.loads(canonical(chunk))
            chunk['durable_interval']={'node':key,'signed_range':[4*a,4*b],'source_commit':SOURCE,
                'trigger_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'attempt':os.environ['GITHUB_RUN_ATTEMPT']}
            raw=canonical(chunk)+b'\n'
        part=chunk['durable_interval']
        expected=[[v,a0,*sg] for _,_,_,v,a0 in choices[a:b] for sg in product(range(2),repeat=2)]
        check(part['node']==key and part['signed_range']==[4*a,4*b] and part['source_commit']==SOURCE
              and chunk['sample_index']==323 and chunk['sample_sha256']==SAMPLE and chunk['input_hosts']==hosts
              and chunk['input_host_sha256']==key and chunk['selected_orbit_zero_based']==orbit
              and chunk['enumeration_exhausted'] and chunk['signed_placements_checked']==len(expected)
              and [w[:4] for w in chunk['witnesses']]==expected
              and Counter(w[4]+':'+str(w[5]) for w in chunk['witnesses'])==chunk['outcomes']
              and len(chunk['survivors'])==chunk['outcomes'].get('survived:0',0),'Invalid interval identity or coverage')
        if not git('ls-tree',cohort,'--',path).stdout:
            c=publish_files({path:raw},f'mo-460505: check positive prefix {key[:12]} signed placements {4*a} to {4*b}',tmp)
            print('PUBLISHED interval',c,4*a,4*b,flush=True);more+=1
        pieces[path]=sha256(raw).hexdigest();binary_ids[path]=chunk['checker_sha256']
        outcomes.update(chunk['outcomes']);rows.extend(chunk['witnesses']);survivors.extend(chunk['survivors']);result=chunk
    result=dict(result);result.pop('durable_interval');result.pop('hosts',None)
    result.update(unsigned_counts_by_unassigned_orbit=full_counts,signed_placements=4*len(choices),
                  signed_placements_checked=len(rows),witnesses=rows,survivors=survivors,outcomes=dict(outcomes),
                  frozen_assignment_excluded_by_this_orbit=not survivors,interval_sha256=pieces,
                  interval_checker_binary_sha256=binary_ids)
    if survivors:result['hosts']=hosts+[survivors[0]['host']]
    return result,more


def run():
    check(os.environ.get('GITHUB_REF')==REF and os.environ.get('GITHUB_REPOSITORY')=='tharunekam/math-work',
          'Ref or repository outside W102')
    check(not sys.flags.optimize and not os.environ.get('PYTHONOPTIMIZE'),'Canonical assertions disabled')
    check(rev('HEAD')==os.environ['GITHUB_SHA'],'Trigger checkout mismatch')
    with tempfile.TemporaryDirectory(prefix='w102-positive-323-') as td:
        tmp=Path(td)
        for sh in (SOURCE,ROOTS,BOOTSTRAP):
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
        if PREFIX not in saved:
            # The complete parent orbit is owned by the external worker. Meanwhile explore
            # only the independently validated two-host child, with no duplicated parent sweep.
            seed_path=SCOPE+'/verified-second-host-471.json'
            source_bytes=git('show',BOOTSTRAP+':'+seed_path).stdout
            check(sha256(source_bytes).hexdigest()==BOOT_HASH,'Bootstrap digest mismatch')
            seed=json.loads(source_bytes)
            hosts=seed['hosts']
            check(seed['source_commit']==SOURCE and seed['first_host_node']==PREFIX and
                  seed['second_host_case_id']==471 and seed['global_stage']=='survived' and
                  seed['global_status']==0 and len(hosts)==2 and hosts[:1]==hosts0 and
                  hosts[1]['orbit']==13 and seed['prefix_sha256']==ident(hosts) and
                  seed['independent_local_replay']['vector_hosts']==2 and
                  seed['ambient_completion_proved'] is False,'Invalid two-host bootstrap')
            queue=deque([(3,hosts)])
            print('Advancing verified two-host 471; external worker owns its parent sweep.',flush=True)
        expanded=0;chunk_progress=0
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
                print('Checking depth',len(hosts),'prefix',key,flush=True)
                result,fresh_chunks=node_chunks(src,checker,hosts,key,tmp,deadline)
                chunk_progress+=fresh_chunks
                if result is None:
                    queue.append((root,hosts))
                    break
                children=audit(result,hosts)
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
            print('more='+str(bool(queue) and (expanded>0 or chunk_progress>0) and not paused).lower(),file=stream)


if __name__=='__main__':
    run()
